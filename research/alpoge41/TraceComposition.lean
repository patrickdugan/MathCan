import CertificateCore

set_option autoImplicit false
set_option warningAsError true

namespace Alpoge41.Certificate

-- Half-open intervals avoid the inclusive-endpoint subtraction in the wire format.
structure Segment where
  lo : Nat
  stop : Nat
  s : Sign
  deriving Repr

def SegmentValid (f : Nat → Int) (r : Segment) : Prop :=
  ∀ k : Nat, r.lo ≤ k → k < r.stop → Holds r.s (f k)

def checkCover (a stop : Nat) : List Segment → Bool
  | [] => decide (a = stop)
  | r :: rs =>
    decide (r.lo = a ∧ a < r.stop ∧ r.stop ≤ stop) &&
      checkCover r.stop stop rs

theorem cover_complete (rs : List Segment) (a stop k : Nat)
    (hc : checkCover a stop rs = true) (ha : a ≤ k) (hk : k < stop) :
    ∃ r, r ∈ rs ∧ r.lo ≤ k ∧ k < r.stop := by
  induction rs generalizing a with
  | nil =>
    have he : a = stop := by simpa [checkCover] using hc
    omega
  | cons r rs ih =>
    have hh : (r.lo = a ∧ a < r.stop ∧ r.stop ≤ stop) ∧
        checkCover r.stop stop rs = true := by simpa [checkCover] using hc
    by_cases h : k < r.stop
    · exact ⟨r, by simp, by omega, h⟩
    · obtain ⟨q, hq, hl, hu⟩ := ih r.stop hh.2 (by omega)
      exact ⟨q, by simp [hq], hl, hu⟩

theorem certified_cover_sound (f : Nat → Int) (rs : List Segment) (a stop k : Nat)
    (hc : checkCover a stop rs = true)
    (valid : ∀ r : Segment, r ∈ rs → SegmentValid f r)
    (ha : a ≤ k) (hk : k < stop) :
    ∃ r, r ∈ rs ∧ r.lo ≤ k ∧ k < r.stop ∧ Holds r.s (f k) := by
  obtain ⟨r, hr, hl, hu⟩ := cover_complete rs a stop k hc ha hk
  exact ⟨r, hr, hl, hu, valid r hr k hl hu⟩

def scaledDiff (f : Nat → Int) (B : Int) (k : Nat) : Int :=
  f (k+1) - B*f k

-- Child interval [lo,stop) covers every edge of parent vertex interval [a,b].
theorem child_up (f : Nat → Int) (B : Int) (a b : Nat)
    (r : Segment) (upward : Bool)
    (child : SegmentValid (scaledDiff f B) r)
    (hlo : r.lo ≤ a) (hhi : b ≤ r.stop)
    (hd : orientSign upward r.s ≠ .negative) :
    Up (orient upward f) B a b := by
  intro k hak hkb
  have hs := child k (by omega) (by omega)
  cases upward <;> cases hsg : r.s <;>
    simp [orientSign, flip, hsg] at hd <;>
    simp [orient, Int.mul_neg] <;>
    simp [Holds, hsg, scaledDiff] at hs <;> omega

theorem compressed_piece_sound (f : Nat → Int) (B : Int) (a b k : Nat)
    (r : Segment) (upward : Bool) (s : Sign)
    (hB : 0 < B) (child : SegmentValid (scaledDiff f B) r)
    (hlo : r.lo ≤ a) (hhi : b ≤ r.stop)
    (hd : orientSign upward r.s ≠ .negative)
    (hc : checkEndpoints (orient upward f) a b (orientSign upward s) = true)
    (hak : a ≤ k) (hkb : k ≤ b) :
    Holds s (f k) := by
  have hup := child_up f B a b r upward child hlo hhi hd
  have hs := endpoints_sound (orient upward f) B a b k (orientSign upward s)
    hB hup hc hak hkb
  cases upward <;> cases s <;> simp [orient, orientSign, flip, Holds] at hs ⊢ <;> omega

-- Verify an MSB-first binary powering trace. This is a separate reference
-- certificate format; the JS checker currently recomputes LSB-first powers.
structure PowerState where
  exp : Nat
  lo : Nat
  hi : Nat
  deriving Repr

structure PowerStep where
  bit : Bool
  squareLo : Nat
  squareHi : Nat
  nextLo : Nat
  nextHi : Nat
  deriving Repr

def advance (x : PowerState) (p : PowerStep) : PowerState :=
  ⟨x.exp+x.exp+(if p.bit then 1 else 0), p.nextLo, p.nextHi⟩

def PowerValid (S b B : Nat) (x : PowerState) : Prop :=
  Encloses S x.lo x.hi (b^x.exp) (B^x.exp)

def checkPowerStep (S l u : Nat) (x : PowerState) (p : PowerStep) : Bool :=
  checkProduct S x.lo x.hi x.lo x.hi p.squareLo p.squareHi &&
    (if p.bit then checkProduct S p.squareLo p.squareHi l u p.nextLo p.nextHi
     else decide (p.nextLo = p.squareLo ∧ p.nextHi = p.squareHi))

theorem power_step_sound (S b B l u : Nat) (x : PowerState) (p : PowerStep)
    (hx : PowerValid S b B x) (hr : Encloses S l u b B)
    (hc : checkPowerStep S l u x p = true) :
    PowerValid S b B (advance x p) := by
  have hh : checkProduct S x.lo x.hi x.lo x.hi p.squareLo p.squareHi = true ∧
      (if p.bit then checkProduct S p.squareLo p.squareHi l u p.nextLo p.nextHi
       else decide (p.nextLo = p.squareLo ∧ p.nextHi = p.squareHi)) = true := by
    simpa [checkPowerStep] using hc
  have hs := product_sound S x.lo x.hi x.lo x.hi p.squareLo p.squareHi
    (b^x.exp) (B^x.exp) (b^x.exp) (B^x.exp) hx hx hh.1
  cases hbit : p.bit with
  | false =>
    have he : p.nextLo = p.squareLo ∧ p.nextHi = p.squareHi := by
      simpa [hbit] using hh.2
    simpa [PowerValid, advance, hbit, he.1, he.2, Nat.pow_add] using hs
  | true =>
    have hm : checkProduct S p.squareLo p.squareHi l u p.nextLo p.nextHi = true := by
      simpa [hbit] using hh.2
    have ht := product_sound S p.squareLo p.squareHi l u p.nextLo p.nextHi
      (b^x.exp * b^x.exp) (B^x.exp * B^x.exp) b B hs hr hm
    simpa [PowerValid, advance, hbit, Nat.pow_succ, Nat.pow_add] using ht

def finishPower (x : PowerState) : List PowerStep → PowerState
  | [] => x
  | p :: ps => finishPower (advance x p) ps

def checkPowerSteps (S l u : Nat) (x : PowerState) : List PowerStep → Bool
  | [] => true
  | p :: ps => checkPowerStep S l u x p && checkPowerSteps S l u (advance x p) ps

theorem power_steps_sound (S b B l u : Nat) (ps : List PowerStep) (x : PowerState)
    (hr : Encloses S l u b B) (hx : PowerValid S b B x)
    (hc : checkPowerSteps S l u x ps = true) :
    PowerValid S b B (finishPower x ps) := by
  induction ps generalizing x with
  | nil => exact hx
  | cons p ps ih =>
    have hh : checkPowerStep S l u x p = true ∧
        checkPowerSteps S l u (advance x p) ps = true := by
      simpa [checkPowerSteps] using hc
    exact ih (advance x p) (power_step_sound S b B l u x p hx hr hh.1) hh.2

def initialPower (S : Nat) : PowerState := ⟨0,S,S⟩

def checkPower (S b B l u k L U : Nat) (ps : List PowerStep) : Bool :=
  let y := finishPower (initialPower S) ps
  decide (0 < S ∧ 0 < b ∧ b ≤ B ∧ l*B ≤ S*b ∧ S*b ≤ u*B) &&
    (checkPowerSteps S l u (initialPower S) ps &&
      decide (y.exp = k ∧ y.lo = L ∧ y.hi = U))

theorem power_sound (S b B l u k L U : Nat) (ps : List PowerStep)
    (hc : checkPower S b B l u k L U ps = true) :
    Encloses S L U (b^k) (B^k) := by
  let y := finishPower (initialPower S) ps
  have hh : (0 < S ∧ 0 < b ∧ b ≤ B ∧ l*B ≤ S*b ∧ S*b ≤ u*B) ∧
      (checkPowerSteps S l u (initialPower S) ps = true ∧
        (y.exp = k ∧ y.lo = L ∧ y.hi = U)) := by
    simpa [checkPower, y] using hc
  have hr : Encloses S l u b B := ⟨hh.1.2.2.2.1, hh.1.2.2.2.2⟩
  have hx : PowerValid S b B (initialPower S) := by
    simp [PowerValid, initialPower, Encloses]
  have hy : PowerValid S b B y :=
    power_steps_sound S b B l u ps (initialPower S) hr hx hh.2.1
  simpa only [PowerValid, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2] using hy

-- Concrete kernel-reduced traces. S=16, ratio=1/2, exponent=3.
def demoPower : List PowerStep :=
  [⟨true,16,16,8,8⟩, ⟨true,4,4,2,2⟩]

theorem power_accept : checkPower 16 1 2 8 8 3 2 2 demoPower = true := by decide
theorem power_exponent_reject : checkPower 16 1 2 8 8 4 2 2 demoPower = false := by decide
theorem power_inward_reject : checkPower 16 1 2 8 8 3 3 3
    [⟨true,16,16,8,8⟩, ⟨true,4,4,3,3⟩] = false := by decide
theorem power_ratio_reject : checkPower 16 1 2 9 9 0 16 16 [] = false := by decide
theorem cover_accept : checkCover 0 8 [⟨0,3,.negative⟩,⟨3,8,.positive⟩] = true := by decide
theorem cover_gap_reject : checkCover 0 8 [⟨0,3,.negative⟩,⟨4,8,.positive⟩] = false := by decide
theorem cover_overlap_reject : checkCover 0 8 [⟨0,3,.negative⟩,⟨2,8,.positive⟩] = false := by decide
theorem cover_empty_reject : checkCover 0 8 [] = false := by decide

#print axioms cover_complete
#print axioms certified_cover_sound
#print axioms child_up
#print axioms compressed_piece_sound
#print axioms power_step_sound
#print axioms power_steps_sound
#print axioms power_sound
#print axioms power_accept
#print axioms power_exponent_reject
#print axioms power_inward_reject
#print axioms power_ratio_reject
#print axioms cover_accept
#print axioms cover_gap_reject
#print axioms cover_overlap_reject
#print axioms cover_empty_reject

end Alpoge41.Certificate

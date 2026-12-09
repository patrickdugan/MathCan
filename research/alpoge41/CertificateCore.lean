import Std

set_option autoImplicit false
set_option warningAsError true

namespace Alpoge41.Certificate

inductive Sign where
  | negative | zero | positive
  deriving DecidableEq, Repr

def Holds (s : Sign) (x : Int) : Prop :=
  match s with
  | .negative => x < 0
  | .zero => x = 0
  | .positive => 0 < x

def flip (s : Sign) : Sign :=
  match s with
  | .negative => .positive
  | .zero => .zero
  | .positive => .negative

def Up (f : Nat → Int) (B : Int) (a b : Nat) : Prop :=
  ∀ k : Nat, a ≤ k → k < b → B * f k ≤ f (k+1)

-- The normalized cross-product identity avoids division and rounding.
theorem scaled_cross (B x y w : Int) :
    y*w - x*(B*w) = (y-B*x)*w := by
  rw [Int.sub_mul]
  congr 1 <;> ac_rfl

-- A generic forward-induction rule, used for both strict and weak signs.
theorem propagate (Q : Nat → Prop) (a b i j : Nat)
    (step : ∀ k : Nat, a ≤ k → k < b → Q k → Q (k+1))
    (hai : a ≤ i) (hij : i ≤ j) (hjb : j ≤ b) (hi : Q i) : Q j := by
  have aux : ∀ n : Nat, i+n ≤ b → Q (i+n) := by
    intro n
    induction n with
    | zero => intro _; simpa using hi
    | succ n ih =>
      intro hn
      have hp : Q (i+n) := ih (by omega)
      exact step (i+n) (by omega) (by omega) hp
  have he : i+(j-i)=j := by omega
  rw [← he]
  exact aux (j-i) (by omega)

theorem up_nonneg (f : Nat → Int) (B : Int) (a b i j : Nat)
    (hB : 0 < B) (h : Up f B a b) (hai : a ≤ i) (hij : i ≤ j)
    (hjb : j ≤ b) (hi : 0 ≤ f i) : 0 ≤ f j := by
  apply propagate (fun k => 0 ≤ f k) a b i j _ hai hij hjb hi
  intro k hak hkb hk
  have hm := Int.mul_nonneg (show 0 ≤ B by omega) hk
  have hs := h k hak hkb
  omega

theorem up_positive (f : Nat → Int) (B : Int) (a b i j : Nat)
    (hB : 0 < B) (h : Up f B a b) (hai : a ≤ i) (hij : i ≤ j)
    (hjb : j ≤ b) (hi : 0 < f i) : 0 < f j := by
  apply propagate (fun k => 0 < f k) a b i j _ hai hij hjb hi
  intro k hak hkb hk
  have hm := Int.mul_pos hB hk
  have hs := h k hak hkb
  omega

-- Endpoint tests are sufficient only with the scaled-step premise.
def checkEndpoints (f : Nat → Int) (a b : Nat) (s : Sign) : Bool :=
  match s with
  | .negative => decide (f b < 0)
  | .zero => decide (f a = 0 ∧ f b = 0)
  | .positive => decide (0 < f a)

theorem endpoints_sound (f : Nat → Int) (B : Int) (a b k : Nat) (s : Sign)
    (hB : 0 < B) (h : Up f B a b) (hc : checkEndpoints f a b s = true)
    (hak : a ≤ k) (hkb : k ≤ b) : Holds s (f k) := by
  cases s with
  | negative =>
    change decide (f b < 0) = true at hc
    have hb : f b < 0 := of_decide_eq_true hc
    change f k < 0
    by_cases hn : f k < 0
    · exact hn
    · have hp := up_nonneg f B a b k b hB h hak hkb (Nat.le_refl b) (by omega)
      omega
  | zero =>
    change decide (f a = 0 ∧ f b = 0) = true at hc
    have he : f a = 0 ∧ f b = 0 := of_decide_eq_true hc
    change f k = 0
    have hn := up_nonneg f B a b a k hB h (Nat.le_refl a) hak hkb (by omega)
    by_cases hp : 0 < f k
    · have hb := up_positive f B a b k b hB h hak hkb (Nat.le_refl b) hp
      omega
    · omega
  | positive =>
    change decide (0 < f a) = true at hc
    exact up_positive f B a b a k hB h (Nat.le_refl a) hak hkb (of_decide_eq_true hc)

-- Finite reference checker for the difference-sign premise. The future
-- compressed trace checker must discharge Up without this linear scan.
def scanUp (f : Nat → Int) (B : Int) (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => scanUp f B a n && decide (B*f (a+n) ≤ f (a+n+1))

theorem scan_sound (f : Nat → Int) (B : Int) (a n : Nat)
    (h : scanUp f B a n = true) : Up f B a (a+n) := by
  induction n with
  | zero => intro k ha hk; omega
  | succ n ih =>
    have hp : scanUp f B a n = true ∧ B*f (a+n) ≤ f (a+n+1) := by
      simpa [scanUp] using h
    intro k ha hk
    by_cases he : k = a+n
    · simpa [he] using hp.2
    · exact ih hp.1 k ha (by omega)

def orient (upward : Bool) (f : Nat → Int) (k : Nat) : Int :=
  if upward then f k else -f k

def orientSign (upward : Bool) (s : Sign) : Sign :=
  if upward then s else flip s

def checkWindow (f : Nat → Int) (B : Int) (a b : Nat) (upward : Bool) (s : Sign) : Bool :=
  decide (0 < B ∧ a ≤ b) &&
    (scanUp (orient upward f) B a (b-a) &&
      checkEndpoints (orient upward f) a b (orientSign upward s))

theorem window_sound (f : Nat → Int) (B : Int) (a b k : Nat)
    (upward : Bool) (s : Sign) (hc : checkWindow f B a b upward s = true)
    (hak : a ≤ k) (hkb : k ≤ b) : Holds s (f k) := by
  have hh : (0 < B ∧ a ≤ b) ∧
      (scanUp (orient upward f) B a (b-a) = true ∧
        checkEndpoints (orient upward f) a b (orientSign upward s) = true) := by
    simpa [checkWindow] using hc
  have he : a+(b-a)=b := by omega
  have hup : Up (orient upward f) B a b := by
    simpa only [he] using scan_sound (orient upward f) B a (b-a) hh.2.1
  have hs := endpoints_sound (orient upward f) B a b k (orientSign upward s)
    hh.1.1 hup hh.2.2 hak hkb
  cases upward <;> cases s <;> simp [orient, orientSign, flip, Holds] at hs ⊢ <;> omega

-- Enclose S*x/d in a natural-number interval via cross multiplication.
-- The mathematical rational interpretation requires d>0; the proof below
-- is an integer inequality even when d=0.
def Encloses (S l u x d : Nat) : Prop := l*d ≤ S*x ∧ S*x ≤ u*d

def checkProduct (S l1 u1 l2 u2 L U : Nat) : Bool :=
  decide (0 < S ∧ L*S ≤ l1*l2 ∧ u1*u2 ≤ U*S)

theorem product_sound (S l1 u1 l2 u2 L U x1 d1 x2 d2 : Nat)
    (h1 : Encloses S l1 u1 x1 d1) (h2 : Encloses S l2 u2 x2 d2)
    (hc : checkProduct S l1 u1 l2 u2 L U = true) :
    Encloses S L U (x1*x2) (d1*d2) := by
  have h : 0 < S ∧ L*S ≤ l1*l2 ∧ u1*u2 ≤ U*S := of_decide_eq_true hc
  constructor
  · have hl : S*(L*(d1*d2)) ≤ S*(S*(x1*x2)) := calc
      _ = (L*S)*(d1*d2) := by ac_rfl
      _ ≤ (l1*l2)*(d1*d2) := Nat.mul_le_mul_right _ h.2.1
      _ = (l1*d1)*(l2*d2) := by ac_rfl
      _ ≤ (S*x1)*(S*x2) := Nat.mul_le_mul h1.1 h2.1
      _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hl h.1
  · have hu : S*(S*(x1*x2)) ≤ S*(U*(d1*d2)) := calc
      _ = (S*x1)*(S*x2) := by ac_rfl
      _ ≤ (u1*d1)*(u2*d2) := Nat.mul_le_mul h1.2 h2.2
      _ = (u1*u2)*(d1*d2) := by ac_rfl
      _ ≤ (U*S)*(d1*d2) := Nat.mul_le_mul_right _ h.2.2
      _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hu h.1

def checkIntervalSign (l u : Int) (s : Sign) : Bool :=
  decide (l ≤ u) && match s with
    | .negative => decide (u < 0)
    | .zero => decide (l = 0 ∧ u = 0)
    | .positive => decide (0 < l)

theorem interval_sign_sound (l u x : Int) (s : Sign)
    (hl : l ≤ x) (hu : x ≤ u) (hc : checkIntervalSign l u s = true) : Holds s x := by
  cases s <;> simp [checkIntervalSign, Holds] at hc ⊢ <;> omega

-- Kernel-reduced admission/rejection fixtures (no native_decide).
def ramp (k : Nat) : Int := Int.ofNat k - 3
def dip (k : Nat) : Int := if k = 1 then -1 else 1

theorem window_accept : checkWindow ramp 1 0 2 true .negative = true := by decide
theorem window_down_accept : checkWindow (fun k => -ramp k) 1 0 2 false .positive = true := by decide
theorem window_interior_reject : checkWindow dip 1 0 2 true .positive = false := by decide
theorem window_bad_base_reject : checkWindow ramp 0 0 2 true .negative = false := by decide
theorem window_bad_order_reject : checkWindow ramp 1 2 0 true .negative = false := by decide
theorem product_accept : checkProduct 16 5 6 9 10 2 4 = true := by decide
theorem product_inward_reject : checkProduct 16 5 6 9 10 3 4 = false := by decide
theorem interval_ambiguous_reject : checkIntervalSign (-1) 1 .zero = false := by decide

#print axioms scaled_cross
#print axioms propagate
#print axioms up_nonneg
#print axioms up_positive
#print axioms endpoints_sound
#print axioms scan_sound
#print axioms window_sound
#print axioms product_sound
#print axioms interval_sign_sound
#print axioms window_accept
#print axioms window_down_accept
#print axioms window_interior_reject
#print axioms window_bad_base_reject
#print axioms window_bad_order_reject
#print axioms product_accept
#print axioms product_inward_reject
#print axioms interval_ambiguous_reject

end Alpoge41.Certificate

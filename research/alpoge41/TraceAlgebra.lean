import Std

set_option autoImplicit false
set_option warningAsError true

namespace Alpoge41.Algebra

-- Pascal basis, evaluated in the integers. A padded coefficient list is
-- permitted: multiplicity is a syntactic upper bound, not a minimal order.
def basis : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => basis n j + basis n (j+1)

def evalFrom : List Int → Nat → Nat → Int
  | [], _, _ => 0
  | c::cs, n, j => c * basis n j + evalFrom cs n (j+1)

def poly (cs : List Int) (n : Nat) : Int := evalFrom cs n 0

theorem pascal_eval (cs : List Int) (n j : Nat) :
    evalFrom cs (n+1) (j+1) = evalFrom cs n j + evalFrom cs n (j+1) := by
  induction cs generalizing j with
  | nil => simp [evalFrom]
  | cons c cs ih =>
    simp only [evalFrom, basis]
    rw [ih (j+1), Int.mul_add]
    omega

theorem poly_shift (cs : List Int) (n : Nat) :
    poly cs (n+1) = poly cs n + poly cs.tail n := by
  cases cs with
  | nil => simp [poly, evalFrom]
  | cons c cs =>
    simp only [poly, evalFrom, List.tail_cons, basis, Nat.zero_add]
    rw [pascal_eval cs n 0]
    omega

theorem eval_scale (a : Int) (cs : List Int) (n j : Nat) :
    evalFrom (cs.map (fun c => a*c)) n j = a * evalFrom cs n j := by
  induction cs generalizing j with
  | nil => simp [evalFrom]
  | cons c cs ih =>
    simp only [List.map_cons, evalFrom, ih, Int.mul_add, Int.mul_assoc]

def mix (a b : Int) : List Int → List Int
  | [] => []
  | c::cs => (a*c+b*cs.headD 0)::mix a b cs

theorem mix_length (a b : Int) (cs : List Int) :
    (mix a b cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [mix, ih]

theorem eval_mix (a b : Int) (cs : List Int) (n j : Nat) :
    evalFrom (mix a b cs) n j =
      a*evalFrom cs n j+b*evalFrom cs.tail n j := by
  induction cs generalizing j with
  | nil => simp [mix, evalFrom]
  | cons c cs ih =>
    have hh : evalFrom cs n j =
        cs.headD 0 * basis n j + evalFrom cs.tail n (j+1) := by
      cases cs <;> simp [evalFrom]
    simp only [mix, evalFrom, List.tail_cons, ih]
    rw [hh]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    ac_rfl

def stepCoeffs (b B : Int) (cs : List Int) : List Int :=
  if b = B then cs.tail.map (fun c => b*c)
  else mix (b-B) b cs

theorem step_eval (b B : Int) (cs : List Int) (n : Nat) :
    poly (stepCoeffs b B cs) n =
      (b-B)*poly cs n + b*poly cs.tail n := by
  by_cases h : b = B
  · subst B
    simp [stepCoeffs, poly, eval_scale]
  · simp [stepCoeffs, h, poly, eval_mix]

theorem step_length_le (b B : Int) (cs : List Int) :
    (stepCoeffs b B cs).length ≤ cs.length := by
  by_cases h : b=B
  · cases cs <;> simp [stepCoeffs,h]
  · simp [stepCoeffs,h,mix_length]

theorem step_length_eq_drop (b : Int) (cs : List Int) (h : cs ≠ []) :
    (stepCoeffs b b cs).length+1 = cs.length := by
  cases cs with
  | nil => contradiction
  | cons c cs => simp [stepCoeffs]

structure Term where
  base : Int
  coeffs : List Int
  deriving Repr

def termValue (t : Term) (n : Nat) : Int := poly t.coeffs n * t.base^n

def transform (B : Int) (t : Term) : Term :=
  ⟨t.base, stepCoeffs t.base B t.coeffs⟩

theorem term_transform (B : Int) (t : Term) (n : Nat) :
    termValue (transform B t) n = termValue t (n+1) - B*termValue t n := by
  simp only [termValue, transform, step_eval, poly_shift, Int.pow_succ,
    Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm]
  omega

def laneValue : List Term → Nat → Int
  | [], _ => 0
  | t::ts, n => termValue t n + laneValue ts n

theorem lane_transform (B : Int) (ts : List Term) (n : Nat) :
    laneValue (ts.map (transform B)) n =
      laneValue ts (n+1)-B*laneValue ts n := by
  induction ts with
  | nil => simp [laneValue]
  | cons t ts ih =>
    simp only [List.map_cons, laneValue, term_transform, ih, Int.mul_add]
    omega

def multiplicity : List Term → Nat
  | [] => 0
  | t::ts => t.coeffs.length + multiplicity ts

theorem lane_length_le (B : Int) (ts : List Term) :
    multiplicity (ts.map (transform B)) ≤ multiplicity ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h := step_length_le t.base B t.coeffs
    simpa [multiplicity, transform] using Nat.add_le_add h ih

theorem lane_length_drop (B : Int) (ts : List Term)
    (t : Term) (hm : t ∈ ts) (hb : t.base=B) (hc : t.coeffs ≠ []) :
    multiplicity (ts.map (transform B)) < multiplicity ts := by
  induction ts with
  | nil => simp at hm
  | cons x xs ih =>
    have hmem : t=x ∨ t∈xs := by simpa using hm
    simp only [List.map_cons, multiplicity, transform]
    rcases hmem with h | h
    · subst x
      have hd := step_length_eq_drop t.base t.coeffs hc
      have hl := lane_length_le B xs
      rw [hb] at hd
      have he : (stepCoeffs t.base B t.coeffs).length+1 = t.coeffs.length := by
        simpa only [hb] using hd
      omega
    · have hl := ih h
      have hx := step_length_le x.base B x.coeffs
      omega

-- Integer Bernoulli bound: avoids rational division entirely.
theorem bernoulli_cross (b g n : Nat) :
    b^n * (b+n*g) ≤ b*(b+g)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : b*(b+(n+1)*g) ≤ (b+n*g)*(b+g) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
        Nat.one_mul]
      omega
    calc
      _ = b^n*(b*(b+(n+1)*g)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ b^n*((b+n*g)*(b+g)) := Nat.mul_le_mul_left _ hstep
      _ = (b^n*(b+n*g))*(b+g) := by ac_rfl
      _ ≤ (b*(b+g)^n)*(b+g) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem block_doubles (b g t : Nat) (hb : 0 < b) (ht : b ≤ t*g) :
    2*b^t ≤ (b+g)^t := by
  have h : b*(2*b^t) ≤ b*(b+g)^t := calc
    _ = b^t*(b+b) := by
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      omega
    _ ≤ b^t*(b+t*g) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := bernoulli_cross b g t
  exact Nat.le_of_mul_le_mul_left h hb

theorem base_power_mono (b B n : Nat) (h : b ≤ B) : b^n ≤ B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simpa only [Nat.pow_succ] using Nat.mul_le_mul ih h

theorem repeated_blocks (b B t m : Nat) (h : 2*b^t ≤ B^t) :
    2^m*b^(t*m) ≤ B^(t*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.mul_succ, Nat.pow_add, Nat.pow_succ]
    calc
      _ = (2^m*b^(t*m))*(2*b^t) := by ac_rfl
      _ ≤ B^(t*m)*B^t := Nat.mul_le_mul ih h

theorem block_remainder (b B t m r : Nat) (hb : b ≤ B)
    (h : 2*b^t ≤ B^t) :
    2^m*b^(t*m+r) ≤ B^(t*m+r) := by
  simp only [Nat.pow_add]
  calc
    _ = (2^m*b^(t*m))*b^r := by ac_rfl
    _ ≤ B^(t*m)*B^r := Nat.mul_le_mul (repeated_blocks b B t m h) (base_power_mono b B r hb)

-- Composition with coefficient envelopes. Their derivation and the
-- persistence of the scalar threshold inequality remain separate gates.
theorem envelope_dominance (L S k d e b B m : Nat)
    (hk : 0 < k) (hb : 0 < b)
    (hs : 2*S*k^e < L*2^m) (hr : 2^m*b^k ≤ B^k) :
    2*S*k^(d+e)*b^k < L*k^d*B^k := by
  have hp : 0 < k^d*b^k := Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos hb)
  calc
    _ = (2*S*k^e)*(k^d*b^k) := by rw [Nat.pow_add]; ac_rfl
    _ < (L*2^m)*(k^d*b^k) := Nat.mul_lt_mul_of_pos_right hs hp
    _ = (L*k^d)*(2^m*b^k) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hr

theorem selected_step_fixture :
    stepCoeffs 3 3 [5,7,11] = [21,33] := by decide
theorem other_step_fixture :
    stepCoeffs 2 3 [5,7,11] = [9,15,-11] := by decide
theorem zero_coeff_fixture : stepCoeffs 3 3 [] = [] := by decide
theorem close_base_fixture : 2*3^3 ≤ (4:Nat)^3 := by decide
theorem short_block_reject : ¬ 2*3^2 ≤ (4:Nat)^2 := by decide

#print axioms pascal_eval
#print axioms poly_shift
#print axioms eval_scale
#print axioms mix_length
#print axioms eval_mix
#print axioms step_eval
#print axioms step_length_le
#print axioms step_length_eq_drop
#print axioms term_transform
#print axioms lane_transform
#print axioms lane_length_le
#print axioms lane_length_drop
#print axioms bernoulli_cross
#print axioms block_doubles
#print axioms base_power_mono
#print axioms repeated_blocks
#print axioms block_remainder
#print axioms envelope_dominance
#print axioms selected_step_fixture
#print axioms other_step_fixture
#print axioms zero_coeff_fixture
#print axioms close_base_fixture
#print axioms short_block_reject

end Alpoge41.Algebra

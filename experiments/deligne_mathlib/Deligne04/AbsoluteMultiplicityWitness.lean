import Mathlib.Tactic

/-! ABS-05: equation-sensitive witness algebra and fixed-polynomial obstruction.
These are algebraic certificate lemmas. The prime valuation and arbitrary
polynomial specialization arguments are given in the research note. -/
namespace MathCan.AbsoluteMultiplicityWitness

theorem wronskian_scaled (p a b da db : ℤ) (k : ℕ)
    (ha : p*da = a-a^(k+1)) (hb : p*db = b-b^(k+1)) :
    p*(da*b-a*db) = a*b*(b^k-a^k) := by
  calc
    p*(da*b-a*db) = (p*da)*b-a*(p*db) := by ring
    _ = a*b*(b^k-a^k) := by rw [ha,hb]; simp only [pow_succ]; ring

theorem cancel_prime (p w u : ℤ) (e : ℕ) (hp : p ≠ 0)
    (h : p*w = p^(e+1)*u) : w = p^e*u := by
  have hz : p*(w-p^e*u) = 0 := by
    calc
      p*(w-p^e*u) = p*w-p^(e+1)*u := by rw [pow_succ]; ring
      _ = 0 := by rw [h]; ring
  have hd := (mul_eq_zero.mp hz).resolve_left hp
  omega

/-- Arbitrarily large positive divisors force an integer to vanish. -/
theorem large_divisor_zero (z : ℤ)
    (h : ∀ B : ℤ, ∃ d : ℤ, B < d ∧ d ∣ z) : z = 0 := by
  by_contra hz
  obtain ⟨d, hd, k, hk⟩ := h (|z|+1)
  have hdpos : 0 < d := by have := abs_nonneg z; omega
  have hkne : k ≠ 0 := by
    intro he
    apply hz
    rw [hk,he,mul_zero]
  have hkpos : 0 < |k| := abs_pos.mpr hkne
  have hkone : 1 ≤ |k| := by omega
  have hbound : d ≤ |z| := by
    calc
      d = d*1 := by ring
      _ ≤ d*|k| := mul_le_mul_of_nonneg_left hkone (le_of_lt hdpos)
      _ = |z| := by rw [hk,abs_mul,abs_of_pos hdpos]
  omega

/-- A specialization congruent to the tested value modulo arbitrarily
large divisors must vanish when those tested values are divisible. -/
theorem specialization_zero (z : ℤ)
    (h : ∀ B : ℤ, ∃ d w q : ℤ, B < d ∧ d ∣ w ∧ w = z+d*q) :
    z = 0 := by
  apply large_divisor_zero
  intro B
  obtain ⟨d,w,q,hd,⟨k,hk⟩,hw⟩ := h B
  refine ⟨d,hd,k-q,?_⟩
  calc
    z = w-d*q := by omega
    _ = d*(k-q) := by rw [hk]; ring

def quadratic (f0 fx fy fxx fxy fyy a b : ℤ) : ℤ :=
  f0+fx*a+fy*b+fxx*a^2+fxy*a*b+fyy*b^2

/-- Six evaluations on the three forced zero lines exclude every
nonzero polynomial of total degree at most two. -/
theorem quadratic_no_go (f0 fx fy fxx fxy fyy : ℤ)
    (h1 : quadratic f0 fx fy fxx fxy fyy 0 1 = 0)
    (h2 : quadratic f0 fx fy fxx fxy fyy 0 3 = 0)
    (h3 : quadratic f0 fx fy fxx fxy fyy 0 5 = 0)
    (h4 : quadratic f0 fx fy fxx fxy fyy 1 0 = 0)
    (h5 : quadratic f0 fx fy fxx fxy fyy 3 0 = 0)
    (h6 : quadratic f0 fx fy fxx fxy fyy 1 (-1) = 0) :
    f0 = 0 ∧ fx = 0 ∧ fy = 0 ∧ fxx = 0 ∧ fxy = 0 ∧ fyy = 0 := by
  norm_num [quadratic] at h1 h2 h3 h4 h5 h6
  omega

/-- Multiplicity divisibility alone already forces the common integer
witness to be at least abc/R; the needed independent upper bound is
the substantive arithmetic problem. -/
theorem common_witness_lower (a b c R w k : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < k)
    (h : R*w = a*b*c*k) : a*b*c ≤ R*w := by
  have hk1 : 1 ≤ k := by omega
  have hprod : 0 ≤ a*b*c := by positivity
  calc
    a*b*c = a*b*c*1 := by ring
    _ ≤ a*b*c*k := mul_le_mul_of_nonneg_left hk1 hprod
    _ = R*w := h.symm

#print axioms wronskian_scaled
#print axioms cancel_prime
#print axioms large_divisor_zero
#print axioms specialization_zero
#print axioms quadratic_no_go
#print axioms common_witness_lower

end MathCan.AbsoluteMultiplicityWitness

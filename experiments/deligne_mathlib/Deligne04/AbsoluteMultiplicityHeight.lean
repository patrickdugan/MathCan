import Mathlib.Tactic

/-! ABS-04: finite-place cancellation and exact integer height certificates.
Global rational prime factorizations and logarithmic estimates are in the
research note; the lemmas here audit the underlying algebra. -/
namespace MathCan.AbsoluteMultiplicityHeight

def markHeight (d u v : ℤ) : ℤ :=
  max d (max |u| (max |v| |v-u|))

theorem finite_part_lower (d u v : ℤ) :
    d ≤ markHeight d u v := by
  unfold markHeight
  exact le_max_left _ _

theorem height_eq_of_nonneg_slopes (d u v : ℤ)
    (hu : 0 ≤ u) (hud : u ≤ d) (hv : 0 ≤ v) (hvd : v ≤ d) :
    markHeight d u v = d := by
  have h1 : |u| ≤ d := abs_le.mpr (by constructor <;> omega)
  have h2 : |v| ≤ d := abs_le.mpr (by constructor <;> omega)
  have h3 : |v-u| ≤ d := abs_le.mpr (by constructor <;> omega)
  unfold markHeight
  exact max_eq_left (max_le h1 (max_le h2 h3))

/-- Factor the exact isolated local power from a common numerator. -/
theorem strip_power (p e t q E : ℤ) (j k : ℕ)
    (hj : j ≤ k) (he : e = p^j * E) :
    e*q+p^k*t = p^j*(E*q+p^(k-j)*t) := by
  have hindex : j + (k-j) = k := by omega
  have hpow : p^k = p^j*p^(k-j) := by rw [← pow_add, hindex]
  rw [he, hpow]
  ring

/-- Once the common local power is removed, the isolated numerator
remains a unit whenever its two factors are units. -/
theorem unit_after_strip (p E q u v a b t : ℤ)
    (he : E*u = 1+p*a) (hq : q*v = 1+p*b) :
    ∃ z : ℤ, (E*q+p*t)*(u*v) = 1+p*z := by
  refine ⟨a+b+p*a*b+t*u*v, ?_⟩
  calc
    (E*q+p*t)*(u*v) = (E*u)*(q*v)+p*t*u*v := by ring
    _ = 1+p*(a+b+p*a*b+t*u*v) := by rw [he,hq]; ring

/-- The primitive integer height of the reciprocal mark includes its
entire finite denominator abc. -/
theorem reciprocal_height_lower (a b c u v : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    c ≤ markHeight (a*b*c) u v := by
  have hab : 1 ≤ a*b := by
    have h : 0 < a*b := mul_pos ha hb
    omega
  calc
    c = 1*c := by ring
    _ ≤ a*b*c := mul_le_mul_of_nonneg_right hab hc
    _ ≤ markHeight (a*b*c) u v := finite_part_lower _ _ _

/-- First exact additive counterexample at depth one, 1+3=4.
The scaled coordinates are (3,-1,-3,-2). -/
theorem depth_one_counterexample :
    markHeight 3 (-1) (-3) = 3 ∧ markHeight 3 (-1) (-3) < 4 := by
  norm_num [markHeight]

/-- On the coprime non-additive family, take exponent m=2^j-1.
The absolute integer height is the common denominator 2^j*3^j.
The coordinates here use the simultaneous sign reversal of the mark. -/
theorem adaptive_family_height (j : ℕ) :
    markHeight ((2:ℤ)^j * (3:ℤ)^j)
      (((2:ℤ)^j-1)*(3:ℤ)^j) ((2:ℤ)^j) = (2:ℤ)^j*(3:ℤ)^j := by
  have h2 : 0 < (2:ℤ)^j := by positivity
  have h3 : 0 < (3:ℤ)^j := by positivity
  apply height_eq_of_nonneg_slopes
  · exact mul_nonneg (by omega) (le_of_lt h3)
  · exact mul_le_mul_of_nonneg_right (by omega) (le_of_lt h3)
  · exact le_of_lt h2
  · calc
      (2:ℤ)^j = (2:ℤ)^j*1 := by ring
      _ ≤ (2:ℤ)^j*(3:ℤ)^j := mul_le_mul_of_nonneg_left (by omega) (le_of_lt h2)

#print axioms finite_part_lower
#print axioms height_eq_of_nonneg_slopes
#print axioms strip_power
#print axioms unit_after_strip
#print axioms reciprocal_height_lower
#print axioms depth_one_counterexample
#print axioms adaptive_family_height

end MathCan.AbsoluteMultiplicityHeight

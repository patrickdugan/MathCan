import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CertDyn14

/-- Young's inequality applied to a signed cross coefficient whose
magnitude is bounded by b. -/
theorem pairYoung (q x y b : ℝ) (hq : |q| ≤ b) :
    -(b*(x^2+y^2)/2) ≤ q*x*y := by
  have hb : 0 ≤ b := (abs_nonneg q).trans hq
  have hxy : |x*y| ≤ (x^2+y^2)/2 := by
    apply abs_le.mpr
    constructor
    · nlinarith only [sq_nonneg (x+y)]
    · nlinarith only [sq_nonneg (x-y)]
  have h : |q*(x*y)| ≤ b*((x^2+y^2)/2) := by
    rw [abs_mul]
    exact mul_le_mul hq hxy (abs_nonneg _) hb
  have hn := neg_abs_le (q*(x*y))
  nlinarith only [h,hn]

/-- A diagonal quadratic term on the normalized unit box. -/
theorem unitSquareLower (a z : ℝ) (hz : |z| ≤ 1) :
    min 0 a ≤ a*z^2 := by
  have hz' := abs_le.mp hz
  have hleft : 0 ≤ 1-z := by linarith only [hz'.2]
  have hright : 0 ≤ 1+z := by linarith only [hz'.1]
  have hz2 : z^2 ≤ 1 := by nlinarith only [mul_nonneg hleft hright]
  by_cases ha : 0 ≤ a
  · exact (min_le_left _ _).trans (mul_nonneg ha (sq_nonneg z))
  · have h := mul_le_mul_of_nonpos_left hz2 (le_of_lt (lt_of_not_ge ha))
    exact (min_le_right _ _).trans (by simpa only [mul_one] using h)

/-- Lower the curvature coefficient before multiplying by a square. -/
theorem coefficientSquareLower (l c z : ℝ) (h : l ≤ c) :
    l*z^2 ≤ c*z^2 :=
  mul_le_mul_of_nonneg_right h (sq_nonneg z)

/-- Preserve the midpoint coefficient and charge its entire interval
uncertainty as a mixed-product remainder. -/
theorem coefficientError (b m x y r A B : ℝ)
    (hb : |b-m| ≤ r) (hx : |x| ≤ A) (hy : |y| ≤ B) :
    m*x*y-r*A*B ≤ b*x*y := by
  have hr : 0 ≤ r := (abs_nonneg (b-m)).trans hb
  have hrA : 0 ≤ r*A := mul_nonneg hr ((abs_nonneg x).trans hx)
  have h : |(b-m)*x*y| ≤ r*A*B := by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul hb hx (abs_nonneg x) hr)
      hy (abs_nonneg y) hrA
  have hn := neg_abs_le ((b-m)*x*y)
  nlinarith only [h,hn]

/-- An improved affine offset can increase a lower surrogate by the
offset increment times the minimum positive denominator. -/
theorem scaledIncrement (margin sigma b old delta smin : ℝ)
    (h : b + delta*sigma ≤ sigma*margin) (hold : old ≤ b)
    (hd : 0 ≤ delta) (hs : smin ≤ sigma) :
    old+delta*smin ≤ sigma*margin :=
  (add_le_add hold (mul_le_mul_of_nonneg_left hs hd)).trans h

end CertDyn14

#print axioms CertDyn14.pairYoung
#print axioms CertDyn14.unitSquareLower
#print axioms CertDyn14.coefficientSquareLower
#print axioms CertDyn14.coefficientError
#print axioms CertDyn14.scaledIncrement

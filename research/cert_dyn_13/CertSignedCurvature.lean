import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CertDyn13

/-- With the exponential series lower bound, this supplies the
global decay estimate x * exp(-x) <= 1/2 for nonnegative x.
The analytic exponential-series premise is separate. -/
theorem quadraticMajorant (x : ℝ) :
    2*x ≤ 1+x+x^2/2 := by
  nlinarith only [sq_nonneg (x-1)]

/-- Preserve the dependence in the sigmoid derivative factor. -/
theorem sigmoidSquare (s : ℝ) :
    s*(1-s) = 1/4-(s-1/2)^2 := by ring

/-- Conditional global curvature cap, using the sign and exponential
decay premises for the real sigmoid. -/
theorem curvatureGlobal (x s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1/4)
    (hsign : x*(1-2*s) ≤ 0) (hdecay : |x| * t ≤ 1/2) :
    |t*(2+x*(1-2*s))| ≤ 1/2 := by
  have hc : |1-2*s| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [hs0,hs1]
  have hsign' := mul_nonpos_of_nonneg_of_nonpos ht0 hsign
  have hterm : |t*(x*(1-2*s))| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg ht0,abs_mul]
    calc
      _ ≤ t*(|x| * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc (abs_nonneg x)) ht0
      _ = |x| * t := by ring
      _ ≤ _ := hdecay
  have hl := neg_abs_le (t*(x*(1-2*s)))
  apply abs_le.mpr
  constructor <;> nlinarith only [ht0,ht1,hsign',hterm,hl]

/-- Signed Taylor remainder lower endpoint. The analytic Taylor
theorem supplies the curvature value and nonnegative square. -/
theorem signedLower (l c z R : ℝ)
    (hl : l ≤ c) (hz : 0 ≤ z) (hR : z ≤ R) :
    min 0 (l*R) ≤ c*z := by
  have h := mul_le_mul_of_nonneg_right hl hz
  by_cases hp : 0 ≤ l
  · exact (min_le_left _ _).trans ((mul_nonneg hp hz).trans h)
  · have hn : l ≤ 0 := le_of_lt (lt_of_not_ge hp)
    exact (min_le_right _ _).trans
      ((mul_le_mul_of_nonpos_left hR hn).trans h)

/-- Signed Taylor remainder upper endpoint. -/
theorem signedUpper (u c z R : ℝ)
    (hu : c ≤ u) (hz : 0 ≤ z) (hR : z ≤ R) :
    c*z ≤ max 0 (u*R) := by
  have h := mul_le_mul_of_nonneg_right hu hz
  by_cases hp : 0 ≤ u
  · exact h.trans ((mul_le_mul_of_nonneg_left hR hp).trans (le_max_right _ _))
  · have hn : u ≤ 0 := le_of_lt (lt_of_not_ge hp)
    exact h.trans ((mul_nonpos_of_nonpos_of_nonneg hn hz).trans (le_max_left _ _))

end CertDyn13

#print axioms CertDyn13.quadraticMajorant
#print axioms CertDyn13.sigmoidSquare
#print axioms CertDyn13.curvatureGlobal
#print axioms CertDyn13.signedLower
#print axioms CertDyn13.signedUpper

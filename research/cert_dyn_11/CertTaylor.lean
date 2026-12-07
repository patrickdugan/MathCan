import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CertDyn11

/-- Sigmoid's derivative factor is nonnegative and bounded by 1/4. -/
theorem sigmoidDerivativeFactor (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 ≤ s*(1-s) ∧ s*(1-s) ≤ 1/4 := by
  constructor
  · exact mul_nonneg h0 (sub_nonneg.mpr h1)
  · nlinarith only [sq_nonneg (s-1/2)]

/-- Algebraic bound on the SiLU second-derivative expression, assuming
the analytic sigmoid derivative identities have been established. -/
theorem siluSecondExpression (x s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |2*(s*(1-s))+x*(s*(1-s)*(1-2*s))| ≤ 1/2 + |x| / 4 := by
  have hs := sigmoidDerivativeFactor s h0 h1
  have hc : |1-2*s| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [h0,h1]
  have ht : |s*(1-s)*(1-2*s)| ≤ 1/4 := by
    rw [abs_mul,abs_of_nonneg hs.1]
    calc
      _ ≤ (1/4:ℝ)*1 := mul_le_mul hs.2 hc (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ |2*(s*(1-s))| + |x*(s*(1-s)*(1-2*s))| := abs_add_le _ _
    _ = 2*(s*(1-s))+ |x| * |s*(1-s)*(1-2*s)| := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hs.1),abs_mul]
    _ ≤ 2*(1/4:ℝ)+ |x| * (1/4:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hs.2 (by norm_num))
        (mul_le_mul_of_nonneg_left ht (abs_nonneg x))
    _ = _ := by ring

/-- The product Taylor identity retains the first-order gate and up
terms and exposes the mixed product and scalar gate remainder. -/
theorem gateProductIdentity (f0 fp g u0 du R : ℝ) :
    (f0+fp*g+R)*(u0+du) -
      (f0*u0+fp*u0*g+f0*du) = fp*g*du+R*(u0+du) := by
  ring

/-- Conditional second-order enclosure for a gated product. Here M
bounds the scalar Taylor remainder divided by the squared deviation. -/
theorem gateProductRemainder (f0 fp g u0 du R M : ℝ)
    (hR : |R| ≤ M* |g| ^ 2) :
    |(f0+fp*g+R)*(u0+du)-(f0*u0+fp*u0*g+f0*du)| ≤
      |fp| * |g| * |du| + M* |g| ^ 2 * |u0+du| := by
  rw [gateProductIdentity]
  calc
    _ ≤ |fp*g*du| + |R*(u0+du)| := abs_add_le _ _
    _ = |fp| * |g| * |du| + |R| * |u0+du| := by simp only [abs_mul]
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hR (abs_nonneg _))

end CertDyn11

#print axioms CertDyn11.sigmoidDerivativeFactor
#print axioms CertDyn11.siluSecondExpression
#print axioms CertDyn11.gateProductIdentity
#print axioms CertDyn11.gateProductRemainder

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace CertDyn20

/-- Polarization of two signed affine deviations, before enclosing
either shared deviation independently. -/
theorem polarizedLinear (a b dg du : ℝ) :
    a*dg+b*du = ((a+b)/2)*(dg+du)+((a-b)/2)*(dg-du) := by
  ring

/-- The exact residual of a gated-product first-order expansion. -/
theorem productRemainderIdentity (f0 fp dg u0 du R : ℝ) :
    (f0+fp*dg+R)*(u0+du)-
      (f0*u0+fp*u0*dg+f0*du) = fp*dg*du+R*(u0+du) := by
  ring

/-- The global SiLU curvature premise supplies a scalar remainder
bound; the mixed product and remaining up factor are charged together. -/
theorem symmetricCurvatureBudget (fp dg du R u : ℝ)
    (hR : |R| ≤ dg^2/4) :
    |fp*dg*du+R*u| ≤ |fp| * |dg| * |du| + (dg^2/4)* |u| := by
  calc
    _ ≤ |fp*dg*du| + |R*u| := abs_add_le _ _
    _ = |fp| * |dg| * |du| + |R| * |u| := by simp only [abs_mul]
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hR (abs_nonneg _))

end CertDyn20

#print axioms CertDyn20.polarizedLinear
#print axioms CertDyn20.productRemainderIdentity
#print axioms CertDyn20.symmetricCurvatureBudget

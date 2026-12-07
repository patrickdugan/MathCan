import Lean

/-! Exact integer ray inequalities for the Newton-integral example.
These are the arithmetic part of the written analytic proof. -/
namespace MathCan.ResolutionTransfer.Newton

def mixed (x y : Nat) : Nat :=
  min (4*x) (min (2*x+2*y) (6*y))

def unmixed (x y : Nat) : Nat :=
  min (4*x) (6*y)

theorem mixed_le_middle (x y : Nat) :
    mixed x y ≤ 2*x+2*y := by
  unfold mixed
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)

theorem mixed_ray_certificate (x y : Nat) :
    mixed x y ≤ 2*(x+y) := by
  have h := mixed_le_middle x y
  omega

theorem mixed_weighted_ray_certificate (x y : Nat) :
    3 * mixed x y ≤ 4*(2*x+y) := by
  have h₁ : mixed x y ≤ 4*x := by
    unfold mixed
    exact Nat.min_le_left _ _
  have h₂ := mixed_le_middle x y
  omega

theorem unmixed_ray_certificate (x y : Nat) :
    5 * unmixed x y ≤ 12*(x+y) := by
  have h₁ : unmixed x y ≤ 4*x := by
    unfold unmixed
    exact Nat.min_le_left _ _
  have h₂ : unmixed x y ≤ 6*y := by
    unfold unmixed
    exact Nat.min_le_right _ _
  omega

/-- Two distinct critical rays certify a full two-dimensional critical cone
    once the analytic cone theorem is available. -/
theorem mixed_critical_rays :
    mixed 1 1 = 4 ∧ mixed 2 1 = 6 := by
  decide

theorem unmixed_critical_ray : unmixed 3 2 = 12 := by
  decide

end MathCan.ResolutionTransfer.Newton

#print axioms MathCan.ResolutionTransfer.Newton.mixed_le_middle
#print axioms MathCan.ResolutionTransfer.Newton.mixed_ray_certificate
#print axioms MathCan.ResolutionTransfer.Newton.mixed_weighted_ray_certificate
#print axioms MathCan.ResolutionTransfer.Newton.unmixed_ray_certificate
#print axioms MathCan.ResolutionTransfer.Newton.mixed_critical_rays
#print axioms MathCan.ResolutionTransfer.Newton.unmixed_critical_ray

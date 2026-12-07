import Lean

/-! Arithmetic and logical skeleton for the MCR-07/08 written theorems.
    No claim to formalize graph completeness, polytope triangulation, or analysis. -/
namespace MathCan.ResolutionTransfer.Auxiliary

theorem scalarRankStep (M px py qx qy : Nat)
    (hy : qy < M)
    (h : py < px ∨ (py = px ∧ qy < qx)) :
    M * py + qy < M * px + qx := by
  rcases h with h | ⟨h, hq⟩
  · have hh : py + 1 ≤ px := by omega
    have hm := Nat.mul_le_mul_left M hh
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  · rw [h]
    omega

inductive Steps {S : Type} (E : S → S → Prop) : Nat → S → S → Prop where
  | nil (x : S) : Steps E 0 x x
  | cons {n : Nat} {x y z : S} :
      E x y → Steps E n y z → Steps E (n + 1) x z

theorem pathRankBound {S : Type} {E : S → S → Prop} (rank : S → Nat)
    (decrease : ∀ x y, E x y → rank y < rank x)
    {n : Nat} {x y : S} (h : Steps E n x y) :
    n + rank y ≤ rank x := by
  induction h with
  | nil x => simp
  | cons hxy tail ih =>
    have hs := decrease _ _ hxy
    omega

theorem noPositiveRankCycle {S : Type} {E : S → S → Prop} (rank : S → Nat)
    (decrease : ∀ x y, E x y → rank y < rank x)
    {n : Nat} {x : S} (h : Steps E n x x) (hn : 0 < n) : False := by
  have hb := pathRankBound rank decrease h
  omega

theorem quotientTwoStepObstruction {S O : Type} (obs : S → O)
    (rank : O → Nat) (x y z : S)
    (h : obs x = obs z)
    (hxy : rank (obs y) < rank (obs x))
    (hyz : rank (obs z) < rank (obs y)) : False := by
  rw [← h] at hyz
  omega

end MathCan.ResolutionTransfer.Auxiliary

namespace MathCan.ResolutionTransfer.NewtonHigher

def mixed3 (x y z : Nat) : Nat := min (2*x + 2*y) (2*z)

theorem mixed3_ray_certificate (x y z : Nat) :
    mixed3 x y z ≤ x+y+z := by
  have h₁ : mixed3 x y z ≤ 2*x+2*y := by
    unfold mixed3
    exact Nat.min_le_left _ _
  have h₂ : mixed3 x y z ≤ 2*z := by
    unfold mixed3
    exact Nat.min_le_right _ _
  omega

theorem mixed3_critical_rays :
    mixed3 1 0 1 = 2 ∧ mixed3 0 1 1 = 2 := by
  decide

def grouped4 (x y z w : Nat) : Nat :=
  2 * min x y + 2 * min z w

theorem grouped4_ray_certificate (x y z w : Nat) :
    grouped4 x y z w ≤ x+y+z+w := by
  have h₁ := Nat.min_le_left x y
  have h₂ := Nat.min_le_right x y
  have h₃ := Nat.min_le_left z w
  have h₄ := Nat.min_le_right z w
  unfold grouped4
  omega

theorem grouped4_critical_rays :
    grouped4 1 1 0 0 = 2 ∧ grouped4 0 0 1 1 = 2 := by
  decide

end MathCan.ResolutionTransfer.NewtonHigher

#print axioms MathCan.ResolutionTransfer.Auxiliary.scalarRankStep
#print axioms MathCan.ResolutionTransfer.Auxiliary.pathRankBound
#print axioms MathCan.ResolutionTransfer.Auxiliary.noPositiveRankCycle
#print axioms MathCan.ResolutionTransfer.Auxiliary.quotientTwoStepObstruction
#print axioms MathCan.ResolutionTransfer.NewtonHigher.mixed3_ray_certificate
#print axioms MathCan.ResolutionTransfer.NewtonHigher.mixed3_critical_rays
#print axioms MathCan.ResolutionTransfer.NewtonHigher.grouped4_ray_certificate
#print axioms MathCan.ResolutionTransfer.NewtonHigher.grouped4_critical_rays

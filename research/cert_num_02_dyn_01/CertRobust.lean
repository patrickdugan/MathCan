import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CertDyn03

/-- Exact two-coordinate Cauchy inequality. -/
theorem cauchyTwo (a b x y : ℝ) :
    (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  calc
    _ = (a^2+b^2)*(x^2+y^2)-(a*y-b*x)^2 := by ring
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

/-- A rank-one intervention u v^T has a squared Euclidean norm bound
expressible solely using the two factor norms. -/
theorem rankOneTwo (u₁ u₂ v₁ v₂ x y : ℝ) :
    (u₁*(v₁*x+v₂*y))^2+(u₂*(v₁*x+v₂*y))^2 ≤
      (u₁^2+u₂^2)*(v₁^2+v₂^2)*(x^2+y^2) := by
  calc
    _ = (u₁^2+u₂^2)*(v₁*x+v₂*y)^2 := by ring
    _ ≤ (u₁^2+u₂^2)*((v₁^2+v₂^2)*(x^2+y^2)) :=
      mul_le_mul_of_nonneg_left (cauchyTwo _ _ _ _)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

/-- A linear output has a certified positive margin on the whole disk,
using only the squared norm of the readout row and the radius. -/
theorem marginFromSquared (a b x y bias m R : ℝ)
    (hstate : x^2+y^2 ≤ R^2) (hgap : 0 ≤ bias-m)
    (hbound : (a^2+b^2)*R^2 ≤ (bias-m)^2) :
    m ≤ bias+a*x+b*y := by
  have hs : (a*x+b*y)^2 ≤ (bias-m)^2 :=
    (cauchyTwo a b x y).trans
      ((mul_le_mul_of_nonneg_left hstate
        (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hbound)
  by_contra! hn
  have h1 : 0 < -(a*x+b*y)-(bias-m) := by linarith only [hn]
  have h2 : 0 < -(a*x+b*y)+(bias-m) := by linarith only [h1,hgap]
  have hp := mul_pos h1 h2
  nlinarith only [hp,hs]

/-- Uniform component Lipschitz estimates compose under addition.
Instantiate the ambient norm with the metric certified for the model. -/
theorem sumLipschitz {E : Type*} [NormedAddCommGroup E]
    (f g : E → E) (x y : E) (a b : ℝ)
    (hf : ‖f x-f y‖ ≤ a*‖x-y‖) (hg : ‖g x-g y‖ ≤ b*‖x-y‖) :
    ‖(f x+g x)-(f y+g y)‖ ≤ (a+b)*‖x-y‖ := by
  rw [show (f x+g x)-(f y+g y) = (f x-f y)+(g x-g y) by abel]
  calc
    _ ≤ ‖f x-f y‖+‖g x-g y‖ := norm_add_le _ _
    _ ≤ a*‖x-y‖+b*‖x-y‖ := add_le_add hf hg
    _ = _ := by ring

/-- Center residual and contraction bounds imply invariance.
The caller must supply a valid uniform bound for every point in the region. -/
theorem invariantBall {E : Type*} [NormedAddCommGroup E]
    (F : E → E) (x c : E) (q R ε : ℝ)
    (hq : 0 ≤ q) (hx : ‖x-c‖ ≤ R)
    (hL : ‖F x-F c‖ ≤ q*‖x-c‖) (he : ‖F c-c‖ ≤ ε)
    (hbudget : q*R+ε ≤ R) :
    ‖F x-c‖ ≤ R := by
  rw [show F x-c = (F x-F c)+(F c-c) by abel]
  calc
    _ ≤ ‖F x-F c‖+‖F c-c‖ := norm_add_le _ _
    _ ≤ q*‖x-c‖+ε := add_le_add hL he
    _ ≤ q*R+ε := add_le_add (mul_le_mul_of_nonneg_left hx hq) (le_refl ε)
    _ ≤ R := hbudget

/-- Every visit stays in the region under a conditional radius recurrence.
The parameter s is the disturbance floor, ε/(1-q) when q<1.
This applies even to time-varying disturbances satisfying the same bounds. -/
theorem boundedOrbit (r : ℕ → ℝ) (q ε R s : ℝ)
    (hq : 0 ≤ q) (hbudget : q*R+ε ≤ R) (hs : ε = (1-q)*s)
    (hinit : r 0 ≤ R) (hstep : ∀ n, r n ≤ R → r (n+1) ≤ q*r n+ε)
    (n : ℕ) : r n ≤ R ∧ r n ≤ q^n*(r 0-s)+s := by
  induction n with
  | zero =>
    exact ⟨hinit, by simp⟩
  | succ n ih =>
    have h := hstep n ih.1
    constructor
    · exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left ih.1 hq) (le_refl ε)).trans hbudget)
    · calc
        _ ≤ q*r n+ε := h
        _ ≤ q*(q^n*(r 0-s)+s)+ε :=
          add_le_add (mul_le_mul_of_nonneg_left ih.2 hq) (le_refl ε)
        _ = _ := by rw [hs, pow_succ]; ring

end CertDyn03

#print axioms CertDyn03.cauchyTwo
#print axioms CertDyn03.rankOneTwo
#print axioms CertDyn03.marginFromSquared
#print axioms CertDyn03.sumLipschitz
#print axioms CertDyn03.invariantBall
#print axioms CertDyn03.boundedOrbit

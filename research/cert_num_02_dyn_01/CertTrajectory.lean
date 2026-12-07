import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CertDyn05

/-- Regional lower bound on the denominator norm from a captured center. -/
theorem regionalNormLower {E : Type*} [NormedAddCommGroup E]
    (x c : E) (ell r : ℝ) (hc : ell ≤ ‖c‖) (hx : ‖x-c‖ ≤ r) :
    ell-r ≤ ‖x‖ := by
  have hrev : ‖c-x‖ ≤ r := by
    calc
      ‖c-x‖ = ‖-(c-x)‖ := (norm_neg _).symm
      _ = ‖x-c‖ := by rw [neg_sub]
      _ ≤ r := hx
  have htri : ‖c‖ ≤ ‖c-x‖ + ‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (c-x) x
  linarith only [hc,hrev,htri]

/-- Squared denominator arithmetic used by the RMSNorm derivative bound.
The analytic formula for the derivative is a separate premise. -/
theorem denominatorWitness (ell n q eps d : ℝ) (h0 : 0 ≤ ell)
    (hn : ell ≤ n) (hcert : d ≤ q^2*(ell^2+eps)) :
    d ≤ q^2*(n^2+eps) := by
  have hn0 : 0 ≤ n := h0.trans hn
  have hs : ell^2 ≤ n^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hn0 h0)]
  exact hcert.trans (mul_le_mul_of_nonneg_left (add_le_add hs (le_refl eps)) (sq_nonneg q))

/-- The signed composition of the two triangular Jacobian families. -/
theorem signedProduct (t e₁ e₂ f₁ f₂ x y : ℝ) :
    (1/2+f₁)*((1+e₁)*x+t*y)-t/2*((1+e₂)*y) =
      ((1/2+f₁)*(1+e₁))*x+t*(f₁-e₂/2)*y ∧
    (1/2+f₂)*((1+e₂)*y) = ((1/2+f₂)*(1+e₂))*y := by
  constructor <;> ring

/-- Preserve signed cancellation in the off-diagonal interval. -/
theorem offDiagonalBound (t e f p q : ℝ)
    (ht : 0 ≤ t) (he : 0 ≤ e) (hep : e ≤ p)
    (hf : 0 ≤ f) (hfq : f ≤ q) :
    |t*(f-e/2)| ≤ t*max q (p/2) := by
  have hleft := le_max_left q (p/2)
  have hright := le_max_right q (p/2)
  have h : |f-e/2| ≤ max q (p/2) := by
    apply abs_le.mpr
    constructor <;> linarith only [he,hep,hf,hfq,hleft,hright]
  rw [abs_mul,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left h ht

/-- Diagonal product interval arithmetic. -/
theorem diagonalBound (e f p q : ℝ)
    (he : 0 ≤ e) (hep : e ≤ p) (hf : 0 ≤ f) (hfq : f ≤ q) :
    (1/2:ℝ) ≤ (1/2+f)*(1+e) ∧
      (1/2+f)*(1+e) ≤ (1/2+q)*(1+p) := by
  constructor
  · have h := mul_le_mul (show (1/2:ℝ) ≤ 1/2+f by linarith only [hf])
        (show (1:ℝ) ≤ 1+e by linarith only [he])
        (show (0:ℝ) ≤ 1 by norm_num) (show 0 ≤ 1/2+f by linarith only [hf])
    simpa only [mul_one] using h
  · exact mul_le_mul (add_le_add (le_refl (1/2:ℝ)) hfq) (add_le_add (le_refl (1:ℝ)) hep)
      (by linarith only [he]) (by linarith only [hf,hfq])

end CertDyn05

#print axioms CertDyn05.regionalNormLower
#print axioms CertDyn05.denominatorWitness
#print axioms CertDyn05.signedProduct
#print axioms CertDyn05.offDiagonalBound
#print axioms CertDyn05.diagonalBound

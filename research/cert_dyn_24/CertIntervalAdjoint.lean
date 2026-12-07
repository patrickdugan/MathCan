import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace CertDyn24

/-- The symmetric RMS differential bilinear form, after substituting
the normalized-vector inner products. The analytic derivative formula
is a separate premise of the numerical adjoint. -/
theorem rmsBilinear (t d wv wh hv : ℝ) :
    t*(wv-wh*hv/d) = t*(wv-hv*wh/d) := by
  rw [mul_comm wh hv]

/-- The centered softmax differential bilinear form is symmetric once
the normalized expectation terms have been substituted. -/
theorem softmaxBilinear (cross meanA meanB : ℝ) :
    cross-meanA*meanB = cross-meanB*meanA := by ring

/-- Given the scalar mean-value identity along the input segment and
coordinatewise product bounds, a directed dot lower bound certifies
the final signed margin. The regional derivative enclosure and the
mean-value identity are explicit premises. -/
theorem meanValueLower {ι : Type*} (s : Finset ι) (g dx lb : ι → ℝ)
    (actual center centerLower : ℝ)
    (hm : actual = center + ∑ i ∈ s, g i*dx i)
    (hc : centerLower ≤ center)
    (h : ∀ i ∈ s, lb i ≤ g i*dx i) :
    centerLower + (∑ i ∈ s, lb i) ≤ actual := by
  rw [hm]
  exact add_le_add hc (Finset.sum_le_sum h)

/-- The exact positive scale can restore a lower bound on a normalized
adjoint dot. Linearity of the actual reverse map is an explicit premise. -/
theorem restoreScaledLower (factor actual normalized lower : ℝ)
    (hf : 0 < factor) (ha : actual = factor * normalized)
    (hl : lower ≤ normalized) :
    factor * lower ≤ actual := by
  rw [ha]
  exact mul_le_mul_of_nonneg_left hl (le_of_lt hf)

end CertDyn24

#print axioms CertDyn24.rmsBilinear
#print axioms CertDyn24.softmaxBilinear
#print axioms CertDyn24.meanValueLower
#print axioms CertDyn24.restoreScaledLower

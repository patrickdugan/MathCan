import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace CertDyn25

/-- The squared norm of the normalized-vector RMS differential
factor cannot exceed the original squared norm. Here a is the
inner product divided by the hidden dimension, hn the squared
normalized-vector norm, and d the dimension. -/
theorem rmsSquaredContraction (wn hn d a : ℝ)
    (hd : 0 ≤ d) (hh : hn ≤ d) :
    wn-2*d*a^2+hn*a^2 ≤ wn := by
  have h1 := mul_le_mul_of_nonneg_right hh (sq_nonneg a)
  have h2 := mul_nonneg hd (sq_nonneg a)
  linarith only [h1,h2]

/-- Nonnegative costs can be averaged using upper probability
endpoints. Normalized mass and the independent maximum bound
are supplied by the analytic attention contract. -/
theorem weightedUpper {ι : Type*} (s : Finset ι)
    (p u c : ι → ℝ)
    (hp : ∀ i ∈ s, p i ≤ u i)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, p i*c i) ≤ ∑ i ∈ s, u i*c i :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hp i hi) (hc i hi)

/-- A bound on E||V||² and a lower bound on ||EV||² bound
the centered second moment, with its identity an explicit premise. -/
theorem varianceUpper (actual second meanSq upper lower : ℝ)
    (h : actual = second-meanSq)
    (hs : second ≤ upper) (hm : lower ≤ meanSq) :
    actual ≤ upper-lower := by
  rw [h]
  linarith only [hs,hm]

/-- Given a regional bound on the integrated loss of a signed
margin, a directed center lower bound implies the final lower sign. -/
theorem marginLossLower (actual center centerLower loss : ℝ)
    (hc : centerLower ≤ center) (hl : center-actual ≤ loss) :
    centerLower-loss ≤ actual := by
  linarith only [hc,hl]

end CertDyn25

#print axioms CertDyn25.rmsSquaredContraction
#print axioms CertDyn25.weightedUpper
#print axioms CertDyn25.varianceUpper
#print axioms CertDyn25.marginLossLower

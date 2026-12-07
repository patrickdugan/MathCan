import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CertDyn10

/-- The digit readout of a residual plus a down-projected activation can
be evaluated directly on the residual and a precomposed coefficient row. -/
theorem fuseResidualReadout {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w h : κ → ℝ) (a : ι → ℝ) (D : κ → ι → ℝ) :
    (∑ j ∈ t, w j * (h j + ∑ i ∈ s, a i * D j i)) =
      (∑ j ∈ t, w j * h j) + ∑ i ∈ s, a i * (∑ j ∈ t, w j * D j i) := by
  have exchange :
      (∑ j ∈ t, w j * (∑ i ∈ s, a i * D j i)) =
        ∑ i ∈ s, a i * (∑ j ∈ t, w j * D j i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [mul_add, Finset.sum_add_distrib, exchange]

/-- A signed digit difference is the exact difference of two head rows. -/
theorem signedHeadDifference {κ : Type*} (t : Finset κ)
    (w v z : κ → ℝ) :
    (∑ j ∈ t, (w j-v j)*z j) =
      (∑ j ∈ t, w j*z j)-(∑ j ∈ t, v j*z j) := by
  simp only [sub_mul, Finset.sum_sub_distrib]

/-- Any certified positive pre-RMS difference proves the corresponding
post-RMS order, for a shared strictly positive normalization scale. -/
theorem positivePreRmsMargin (scale winner other lo : ℝ)
    (hs : 0 < scale) (hl : lo ≤ winner-other) (hp : 0 < lo) :
    scale*other < scale*winner := by
  apply mul_lt_mul_of_pos_left _ hs
  linarith only [hl,hp]

/-- A lower bound on each independently enclosed contribution implies
a lower bound on their sum; no independence assumption is needed. -/
theorem residualMargin (r a lr la : ℝ)
    (hr : lr ≤ r) (ha : la ≤ a) :
    lr+la ≤ r+a :=
  add_le_add hr ha

end CertDyn10

#print axioms CertDyn10.fuseResidualReadout
#print axioms CertDyn10.signedHeadDifference
#print axioms CertDyn10.positivePreRmsMargin
#print axioms CertDyn10.residualMargin

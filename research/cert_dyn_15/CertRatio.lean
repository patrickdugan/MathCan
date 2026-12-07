import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CertDyn15

/-- Each coordinate of the signed residual has an interval lower witness. -/
theorem residualTermLower (l u w x t : ℝ)
    (hl : l ≤ w) (hu : w ≤ u) :
    min (l*(x-t)) (u*(x-t)) ≤ w*(x-t) := by
  by_cases h : 0 ≤ x-t
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl h)
  · exact (min_le_right _ _).trans
      (mul_le_mul_of_nonpos_right hu (le_of_lt (lt_of_not_ge h)))

/-- Each coordinate of the signed residual has an interval upper witness. -/
theorem residualTermUpper (l u w x t : ℝ)
    (hl : l ≤ w) (hu : w ≤ u) :
    w*(x-t) ≤ max (l*(x-t)) (u*(x-t)) := by
  by_cases h : 0 ≤ x-t
  · exact (mul_le_mul_of_nonneg_right hu h).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right hl (le_of_lt (lt_of_not_ge h))).trans
      (le_max_left _ _)

/-- A nonnegative lower dual residual proves the weighted-average threshold
for every weight vector in the box having positive total mass. -/
theorem ratioLower {ι : Type*} (s : Finset ι) (l u w v : ι → ℝ) (t : ℝ)
    (hl : ∀ i ∈ s, l i ≤ w i) (hu : ∀ i ∈ s, w i ≤ u i)
    (hm : 0 < ∑ i ∈ s, w i)
    (hd : 0 ≤ ∑ i ∈ s, min (l i*(v i-t)) (u i*(v i-t))) :
    t ≤ (∑ i ∈ s, w i*v i)/(∑ i ∈ s, w i) := by
  have hb : 0 ≤ ∑ i ∈ s, w i*(v i-t) :=
    hd.trans (Finset.sum_le_sum fun i hi => residualTermLower (l i) (u i) (w i) (v i) t (hl i hi) (hu i hi))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hb
  apply (le_div_iff₀ hm).mpr
  linarith only [hb, mul_comm t (∑ i ∈ s, w i)]

/-- A nonpositive upper dual residual proves the reverse threshold. -/
theorem ratioUpper {ι : Type*} (s : Finset ι) (l u w v : ι → ℝ) (t : ℝ)
    (hl : ∀ i ∈ s, l i ≤ w i) (hu : ∀ i ∈ s, w i ≤ u i)
    (hm : 0 < ∑ i ∈ s, w i)
    (hd : (∑ i ∈ s, max (l i*(v i-t)) (u i*(v i-t))) ≤ 0) :
    (∑ i ∈ s, w i*v i)/(∑ i ∈ s, w i) ≤ t := by
  have hb : (∑ i ∈ s, w i*(v i-t)) ≤ 0 :=
    (Finset.sum_le_sum fun i hi => residualTermUpper (l i) (u i) (w i) (v i) t (hl i hi) (hu i hi)).trans hd
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hb
  apply (div_le_iff₀ hm).mpr
  linarith only [hb, mul_comm t (∑ i ∈ s, w i)]

/-- Nonnegative masses preserve the lower and upper value enclosures. -/
theorem weightedValueBounds {ι : Type*} (s : Finset ι) (w l v u : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hl : ∀ i ∈ s, l i ≤ v i) (hu : ∀ i ∈ s, v i ≤ u i) :
    (∑ i ∈ s, w i*l i) ≤ (∑ i ∈ s, w i*v i) ∧
      (∑ i ∈ s, w i*v i) ≤ (∑ i ∈ s, w i*u i) :=
  ⟨Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hl i hi) (hw i hi),
   Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hu i hi) (hw i hi)⟩

end CertDyn15

#print axioms CertDyn15.residualTermLower
#print axioms CertDyn15.residualTermUpper
#print axioms CertDyn15.ratioLower
#print axioms CertDyn15.ratioUpper
#print axioms CertDyn15.weightedValueBounds

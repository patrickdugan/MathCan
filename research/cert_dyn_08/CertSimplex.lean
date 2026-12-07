import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CertDyn08

/-- Subtracting a shared threshold from the values preserves the objective
up to that threshold times the total probability mass. -/
theorem massShift {ι : Type*} (s : Finset ι) (p v : ι → ℝ) (t : ℝ)
    (hm : ∑ i ∈ s, p i = 1) :
    t + ∑ i ∈ s, (v i - t)*p i = ∑ i ∈ s, v i*p i := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, mul_one]
  ring

/-- A box-constrained simplex dual lower witness. -/
theorem simplexLower {ι : Type*} (s : Finset ι) (p l u v : ι → ℝ) (t : ℝ)
    (hm : ∑ i ∈ s, p i = 1)
    (hl : ∀ i ∈ s, l i ≤ p i) (hu : ∀ i ∈ s, p i ≤ u i) :
    t + ∑ i ∈ s, min ((v i-t)*l i) ((v i-t)*u i) ≤
      ∑ i ∈ s, v i*p i := by
  have hterm : ∀ i ∈ s, min ((v i-t)*l i) ((v i-t)*u i) ≤ (v i-t)*p i := by
    intro i hi
    by_cases h : 0 ≤ v i-t
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hl i hi) h)
    · exact (min_le_right _ _).trans
        (mul_le_mul_of_nonpos_left (hu i hi) (le_of_lt (lt_of_not_ge h)))
  calc
    _ ≤ t + ∑ i ∈ s, (v i-t)*p i :=
      add_le_add (le_refl t) (Finset.sum_le_sum hterm)
    _ = _ := massShift s p v t hm

/-- The corresponding box-constrained simplex dual upper witness. -/
theorem simplexUpper {ι : Type*} (s : Finset ι) (p l u v : ι → ℝ) (t : ℝ)
    (hm : ∑ i ∈ s, p i = 1)
    (hl : ∀ i ∈ s, l i ≤ p i) (hu : ∀ i ∈ s, p i ≤ u i) :
    (∑ i ∈ s, v i*p i) ≤ t + ∑ i ∈ s, max ((v i-t)*l i) ((v i-t)*u i) := by
  have hterm : ∀ i ∈ s, (v i-t)*p i ≤ max ((v i-t)*l i) ((v i-t)*u i) := by
    intro i hi
    by_cases h : 0 ≤ v i-t
    · exact (mul_le_mul_of_nonneg_left (hu i hi) h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (hl i hi) (le_of_lt (lt_of_not_ge h))).trans
        (le_max_left _ _)
  calc
    _ = t + ∑ i ∈ s, (v i-t)*p i := (massShift s p v t hm).symm
    _ ≤ _ := add_le_add (le_refl t) (Finset.sum_le_sum hterm)

/-- A feasible greedy allocation is optimal for minimization if entries
below the cutoff are full and entries above it are at their floor. -/
theorem cutoffMinimum {ι : Type*} (s : Finset ι) (p z l u v : ι → ℝ) (t : ℝ)
    (hm : ∑ i ∈ s, p i = 1) (hz : ∑ i ∈ s, z i = 1)
    (hl : ∀ i ∈ s, l i ≤ p i) (hu : ∀ i ∈ s, p i ≤ u i)
    (hfloor : ∀ i ∈ s, t < v i → z i = l i)
    (hcap : ∀ i ∈ s, v i < t → z i = u i) :
    (∑ i ∈ s, v i*z i) ≤ ∑ i ∈ s, v i*p i := by
  have hterm : ∀ i ∈ s, (v i-t)*z i ≤ (v i-t)*p i := by
    intro i hi
    rcases lt_trichotomy (v i) t with h | h | h
    · rw [hcap i hi h]
      exact mul_le_mul_of_nonpos_left (hu i hi) (sub_nonpos.mpr (le_of_lt h))
    · simp [h]
    · rw [hfloor i hi h]
      exact mul_le_mul_of_nonneg_left (hl i hi) (sub_nonneg.mpr (le_of_lt h))
  calc
    _ = t + ∑ i ∈ s, (v i-t)*z i := (massShift s z v t hz).symm
    _ ≤ t + ∑ i ∈ s, (v i-t)*p i :=
      add_le_add (le_refl t) (Finset.sum_le_sum hterm)
    _ = _ := massShift s p v t hm

/-- The maximum uses the reverse cutoff conditions. -/
theorem cutoffMaximum {ι : Type*} (s : Finset ι) (p z l u v : ι → ℝ) (t : ℝ)
    (hm : ∑ i ∈ s, p i = 1) (hz : ∑ i ∈ s, z i = 1)
    (hl : ∀ i ∈ s, l i ≤ p i) (hu : ∀ i ∈ s, p i ≤ u i)
    (hfloor : ∀ i ∈ s, v i < t → z i = l i)
    (hcap : ∀ i ∈ s, t < v i → z i = u i) :
    (∑ i ∈ s, v i*p i) ≤ ∑ i ∈ s, v i*z i := by
  have hterm : ∀ i ∈ s, (v i-t)*p i ≤ (v i-t)*z i := by
    intro i hi
    rcases lt_trichotomy (v i) t with h | h | h
    · rw [hfloor i hi h]
      exact mul_le_mul_of_nonpos_left (hl i hi) (sub_nonpos.mpr (le_of_lt h))
    · simp [h]
    · rw [hcap i hi h]
      exact mul_le_mul_of_nonneg_left (hu i hi) (sub_nonneg.mpr (le_of_lt h))
  calc
    _ = t + ∑ i ∈ s, (v i-t)*p i := (massShift s p v t hm).symm
    _ ≤ t + ∑ i ∈ s, (v i-t)*z i :=
      add_le_add (le_refl t) (Finset.sum_le_sum hterm)
    _ = _ := massShift s z v t hz

end CertDyn08

#print axioms CertDyn08.massShift
#print axioms CertDyn08.simplexLower
#print axioms CertDyn08.simplexUpper
#print axioms CertDyn08.cutoffMinimum
#print axioms CertDyn08.cutoffMaximum

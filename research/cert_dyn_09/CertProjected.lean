import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CertDyn09

/-- Move a fixed signed output projection inside an attention head's
weighted value combination. No restriction on the signs of w. -/
theorem projectInside {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (p : ι → ℝ) (v : ι → κ → ℝ) (w : κ → ℝ) :
    (∑ j ∈ t, w j * (∑ i ∈ s, p i * v i j)) =
      ∑ i ∈ s, p i * (∑ j ∈ t, w j * v i j) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A shared attention probability preserves a signed cancellation. -/
theorem sharedCancellation {ι : Type*} (s : Finset ι) (p v : ι → ℝ) :
    (∑ i ∈ s, p i * (v i - v i)) = 0 := by
  simp

/-- Finite interval sums across heads preserve all head bounds. -/
theorem sumHeadBounds {ι : Type*} (s : Finset ι) (l x u : ι → ℝ)
    (hl : ∀ i ∈ s, l i ≤ x i) (hu : ∀ i ∈ s, x i ≤ u i) :
    (∑ i ∈ s, l i) ≤ (∑ i ∈ s, x i) ∧
    (∑ i ∈ s, x i) ≤ (∑ i ∈ s, u i) :=
  ⟨Finset.sum_le_sum hl, Finset.sum_le_sum hu⟩

/-- Intersect independently sound intervals for the same scalar. -/
theorem intersectBounds (x l₁ u₁ l₂ u₂ : ℝ)
    (h₁ : l₁ ≤ x) (h₂ : x ≤ u₁) (h₃ : l₂ ≤ x) (h₄ : x ≤ u₂) :
    max l₁ l₂ ≤ x ∧ x ≤ min u₁ u₂ :=
  ⟨max_le h₁ h₃, le_min h₂ h₄⟩

end CertDyn09

#print axioms CertDyn09.projectInside
#print axioms CertDyn09.sharedCancellation
#print axioms CertDyn09.sumHeadBounds
#print axioms CertDyn09.intersectBounds

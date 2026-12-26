import Init

/-! Elementary finite certificate skeleton for MCR-02/03.
    This file does not formalize rational polyhedral geometry or integration.
    Check against the repository's pinned Lean version before corpus admission. -/
namespace MathCan.ResolutionTransfer

def IsMinOn {I : Type} (cost : I → Nat) (candidates : List I) (i : I) : Prop :=
  i ∈ candidates ∧ ∀ j, j ∈ candidates → cost i ≤ cost j

theorem existsMinOnCons {I : Type} (cost : I → Nat) (a : I) (xs : List I) :
    ∃ i, IsMinOn cost (a :: xs) i := by
  induction xs generalizing a with
  | nil =>
    refine ⟨a, by simp [IsMinOn]⟩
  | cons b bs ih =>
    obtain ⟨i, hi, hmin⟩ := ih b
    by_cases h : cost a ≤ cost i
    · refine ⟨a, List.mem_cons.mpr (Or.inl rfl), ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with hja | hj
      · subst j
        exact Nat.le_refl _
      · exact Nat.le_trans h (hmin j hj)
    · refine ⟨i, List.mem_cons.mpr (Or.inr hi), ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with hja | hj
      · subst j
        exact Nat.le_of_lt (Nat.lt_of_not_ge h)
      · exact hmin j hj

theorem minOnOverlap {I : Type} (cost : I → Nat) (xs : List I) (i j : I)
    (hi : IsMinOn cost xs i) (hj : IsMinOn cost xs j) :
    cost i = cost j :=
  Nat.le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)

theorem scaledCostBound (x y a b : Nat) (h : x ≤ y) :
    a * x + b ≤ a * y + b :=
  Nat.add_le_add_right (Nat.mul_le_mul_left a h) b

/-- A common scalar multiplier preserves equality on a shared cell. -/
theorem scaledOverlap (a b k : Nat) (h : a = b) :
    k * a = k * b := by
  rw [h]

/-- The radial and angular gates are independent: a failed component
    suffices to reject the conjunctive arithmetic certificate. -/
theorem gateReject (radial angular : Prop) (h : ¬ radial ∨ ¬ angular) :
    ¬ (radial ∧ angular) := by
  intro both
  cases h with
  | inl hr => exact hr both.1
  | inr ha => exact ha both.2

end MathCan.ResolutionTransfer

#print axioms MathCan.ResolutionTransfer.existsMinOnCons
#print axioms MathCan.ResolutionTransfer.minOnOverlap
#print axioms MathCan.ResolutionTransfer.scaledCostBound
#print axioms MathCan.ResolutionTransfer.scaledOverlap
#print axioms MathCan.ResolutionTransfer.gateReject

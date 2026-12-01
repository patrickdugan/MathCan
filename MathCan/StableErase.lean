import Init

/-!
Core-only exact arithmetic certificates. The real finite-coordinate energy
identity and its Mathlib proof candidate are retained in commit
5e7803547a0bd48c35fd842a63177e24d1f6e325; MathCan has no Mathlib dependency.
-/
namespace MathCan.StableErase

/-- A single oblique erase sends (1,-2) to (16/25,-62/25).
Cross-multiplied strict squared-energy increase. -/
theorem oblique_energy_increase : 16*16 + 62*62 > 5*625 := by
  decide

/-- Positive conjugated numerator matrix for the two-erase product.
The denominator of one pair is 625; 688/625 > 11/10. -/
def grow : Nat → Nat × Nat
  | 0 => (3, 2)
  | n+1 =>
    (544*(grow n).1 + 300*(grow n).2,
     192*(grow n).1 + 400*(grow n).2)

theorem pair_step_lower (x y r : Nat)
    (hx : 3*r ≤ x) (hy : 2*r ≤ y) :
    3*(r*688) ≤ 544*x+300*y ∧
    2*(r*688) ≤ 192*x+400*y := by
  constructor <;> omega

theorem pair_growth (n : Nat) :
    3*688^n ≤ (grow n).1 ∧ 2*688^n ≤ (grow n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨hx, hy⟩
    simp only [grow, Nat.pow_succ]
    exact pair_step_lower (grow n).1 (grow n).2 (688^n) hx hy

theorem pair_growth_stronger_than_one_point_one :
    688*10 > 625*11 := by decide

theorem energy_switching (E : Nat → Nat)
    (h : ∀ n, E (n+1) ≤ E n) (n : Nat) : E n ≤ E 0 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (h n) ih

theorem energy_budget (E : Nat → Nat) (C : Nat)
    (h : ∀ n, E (n+1) ≤ E n + C) (n : Nat) :
    E n ≤ E 0 + n*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul]
    have hs := h n
    omega

#print axioms oblique_energy_increase
#print axioms pair_step_lower
#print axioms pair_growth
#print axioms energy_switching
#print axioms energy_budget

end MathCan.StableErase

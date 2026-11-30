import Mathlib

namespace StableErase

open scoped BigOperators

theorem erase_energy_fin {ι : Type*} [Fintype ι] (u x : ι → ℝ) :
    (∑ i, (x i - u i * (∑ j, u j * x j)) ^ 2) =
    (∑ i, x i ^ 2) - (2 - ∑ i, u i ^ 2) * (∑ j, u j * x j) ^ 2 := by
  let p : ℝ := ∑ j, u j * x j
  change (∑ i, (x i - u i * p) ^ 2) =
    (∑ i, x i ^ 2) - (2 - ∑ i, u i ^ 2) * p ^ 2
  calc
    _ = ∑ i, (x i ^ 2 - (2 * p) * (u i * x i) + p ^ 2 * u i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      change (∑ i, x i ^ 2) - (2 * p) * p + p ^ 2 * (∑ i, u i ^ 2) = _
      ring

theorem erase_nonexpansive_fin {ι : Type*} [Fintype ι] (u x : ι → ℝ)
    (h : (∑ i, u i ^ 2) ≤ 2) :
    (∑ i, (x i - u i * (∑ j, u j * x j)) ^ 2) ≤ ∑ i, x i ^ 2 := by
  rw [erase_energy_fin]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))

theorem switched_energy (E : ℕ → ℝ)
    (h : ∀ n, E (n+1) ≤ E n) (n : ℕ) : E n ≤ E 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (h n) ih

theorem oblique_counterexample :
    (16/25 : ℝ)^2 + (-62/25 : ℝ)^2 > 1^2 + (-2 : ℝ)^2 := by
  norm_num

-- Conjugated product of the two admissible gated erasures.
def grow : ℕ → ℝ × ℝ
  | 0 => (3,2)
  | n+1 =>
    ((544/625) * (grow n).1 + (300/625) * (grow n).2,
     (192/625) * (grow n).1 + (400/625) * (grow n).2)

theorem switched_growth (n : ℕ) :
    3 * (11/10 : ℝ)^n ≤ (grow n).1 ∧
    2 * (11/10 : ℝ)^n ≤ (grow n).2 := by
  induction n with
  | zero => norm_num [grow]
  | succ n ih =>
    rcases ih with ⟨hx, hy⟩
    have hp : 0 ≤ (11/10 : ℝ)^n := by positivity
    simp only [grow, pow_succ]
    constructor <;> linarith

theorem bounded_step (r rho w R : ℝ) (hr : r ≤ R)
    (hρ : 0 ≤ rho) (hw : w ≤ (1-rho)*R) : rho*r+w ≤ R := by
  have h := mul_le_mul_of_nonneg_left hr hρ
  nlinarith

theorem energy_budget (E : ℕ → ℝ) (C : ℝ)
    (h : ∀ n, E (n+1) ≤ E n + C) (n : ℕ) :
    E n ≤ E 0 + (n : ℝ)*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [h n]

#print axioms erase_energy_fin
#print axioms erase_nonexpansive_fin
#print axioms switched_growth

end StableErase

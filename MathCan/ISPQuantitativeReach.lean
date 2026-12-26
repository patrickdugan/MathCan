import Init

/-!
# ISP-08: finite polynomial coefficient recovery and strict Split thresholds

The diagonal map represents the Krylov map of a weighted shift at its first
basis vector, after supplying its nonzero path products. The analytic inverse
norm and determinant estimates are proved in the accompanying research note.
The infinite-dimensional uniform Reach constant remains outside this file.
-/

namespace MathCan.ISPQuantitativeReach

def diagonal {n : Nat} (p c : Fin n → Rat) : Fin n → Rat := fun i => p i * c i
def coefficients {n : Nat} (p y : Fin n → Rat) : Fin n → Rat := fun i => y i / p i

theorem diagonal_reaches_every_target {n : Nat} (p y : Fin n → Rat)
    (hp : ∀ i, p i ≠ 0) : diagonal p (coefficients p y) = y := by
  funext i
  simp only [diagonal, coefficients]
  rw [Rat.mul_comm, Rat.div_mul_cancel (hp i)]

theorem diagonal_coefficients_unique {n : Nat} (p y c : Fin n → Rat)
    (hp : ∀ i, p i ≠ 0) (h : diagonal p c = y) : c = coefficients p y := by
  funext i
  have hi := congrFun h i
  simp only [diagonal] at hi
  change c i = y i / p i
  rw [← hi, Rat.mul_comm (p i) (c i), Rat.mul_div_cancel (hp i)]

theorem missing_product_blocks_unit_target {n : Nat} (p c : Fin n → Rat) (j : Fin n)
    (hp : p j = 0) : diagonal p c j ≠ 1 := by
  simp [diagonal, hp]

theorem weak_bridge_unit_recovery :
    (1 / 2 : Rat) * (1 / 1024) * 2048 = 1 := by
  decide +kernel

theorem weak_bridge_budget_2047_fails :
    (1 / 2 : Rat) * (1 / 1024) * 2047 < 1 := by
  decide +kernel

/-- Cross multiplication of 48/m < p/q, with positive denominators supplied
by the surrounding rational model. -/
def splitWithin (m p q : Nat) : Prop := 48 * q < m * p

def splitThreshold (p q : Nat) : Nat := (48 * q) / p + 1

theorem threshold_sufficient (p q : Nat) (hp : 0 < p) :
    splitWithin (splitThreshold p q) p q := by
  apply (Nat.div_lt_iff_lt_mul hp).mp
  exact Nat.lt_succ_self _

theorem threshold_minimal (m p q : Nat) (hp : 0 < p)
    (h : splitWithin m p q) : splitThreshold p q ≤ m := by
  have hm := (Nat.div_lt_iff_lt_mul hp).mpr h
  exact hm

def copies (m : Nat) : Nat := 8 * m * m + 2
def dimension (m : Nat) : Nat := 3 * copies m

theorem dimension_formula (m : Nat) : dimension m = 24 * m * m + 6 := by
  simp only [dimension, copies, Nat.mul_add, Nat.mul_assoc]
  omega

theorem strict_unit_error_threshold : splitThreshold 1 1 = 49 := by decide +kernel
theorem unit_error_dimension : dimension (splitThreshold 1 1) = 57630 := by decide +kernel
theorem half_error_dimension : dimension (splitThreshold 1 2) = 225822 := by decide +kernel

#print axioms diagonal_reaches_every_target
#print axioms diagonal_coefficients_unique
#print axioms missing_product_blocks_unit_target
#print axioms weak_bridge_unit_recovery
#print axioms weak_bridge_budget_2047_fails
#print axioms threshold_sufficient
#print axioms threshold_minimal
#print axioms dimension_formula
#print axioms strict_unit_error_threshold
#print axioms unit_error_dimension
#print axioms half_error_dimension

end MathCan.ISPQuantitativeReach

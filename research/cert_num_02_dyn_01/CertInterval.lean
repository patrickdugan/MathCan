import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CertDyn06

/-- Radius enclosure used by centered interval matrix multiplication. -/
theorem centeredProduct (a b x y r s : ℝ)
    (hx : |x-a| ≤ r) (hy : |y-b| ≤ s) :
    |x*y-a*b| ≤ |a| * s+r* |b| +r*s := by
  have hr : 0 ≤ r := (abs_nonneg (x-a)).trans hx
  have h1 : |a*(y-b)| ≤ |a| * s := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg a)
  have h2 : |(x-a)*b| ≤ r* |b| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg b)
  have h3 : |(x-a)*(y-b)| ≤ r*s := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg (y-b)) hr
  rw [show x*y-a*b = a*(y-b)+(x-a)*b+(x-a)*(y-b) by ring]
  calc
    _ ≤ |a*(y-b)+(x-a)*b| + |(x-a)*(y-b)| := abs_add_le _ _
    _ ≤ (|a*(y-b)| + |(x-a)*b|) + |(x-a)*(y-b)| :=
      add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3

/-- Summing enclosed errors is valid even when the sources are correlated. -/
theorem centeredSum (a b x y r s : ℝ)
    (hx : |x-a| ≤ r) (hy : |y-b| ≤ s) :
    |(x+y)-(a+b)| ≤ r+s := by
  rw [show (x+y)-(a+b) = (x-a)+(y-b) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

/-- An outward interval for a winning logit proves strict ordering. -/
theorem winningMargin (winner other lower upper : ℝ)
    (hw : lower ≤ winner) (ho : other ≤ upper) (hm : upper < lower) :
    other < winner :=
  lt_of_le_of_lt ho (lt_of_lt_of_le hm hw)

end CertDyn06

#print axioms CertDyn06.centeredProduct
#print axioms CertDyn06.centeredSum
#print axioms CertDyn06.winningMargin

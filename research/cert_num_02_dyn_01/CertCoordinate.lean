import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CertDyn07

/-- Cross-multiplied monotonicity of x²/(x²+C) for a nonnegative
squared coordinate x² and strictly positive other-energy C. -/
theorem ownEnergyMonotone (a b c : ℝ) (hab : a ≤ b) (hc : 0 ≤ c) :
    a*(b+c) ≤ b*(a+c) := by
  have h := mul_le_mul_of_nonneg_right hab hc
  nlinarith only [h]

/-- Increasing the other-coordinate energy reduces the squared magnitude
of the normalized coordinate, after multiplication by positive denominators. -/
theorem otherEnergyAntitone (a c d : ℝ) (ha : 0 ≤ a) (hcd : c ≤ d) :
    a*(a+c) ≤ a*(a+d) := by
  have h := mul_le_mul_of_nonneg_left hcd ha
  nlinarith only [h]

/-- Shared positive normalization cannot alter a strict ordering. -/
theorem positiveScaleOrdering (k x y : ℝ) (hk : 0 < k) (h : y < x) :
    k*y < k*x :=
  mul_lt_mul_of_pos_left h hk

/-- A directly enclosed difference suffices for a strict winner. -/
theorem pairedMargin (winner other lower : ℝ)
    (hbound : lower ≤ winner-other) (hpositive : 0 < lower) :
    other < winner := by
  linarith only [hbound,hpositive]

end CertDyn07

#print axioms CertDyn07.ownEnergyMonotone
#print axioms CertDyn07.otherEnergyAntitone
#print axioms CertDyn07.positiveScaleOrdering
#print axioms CertDyn07.pairedMargin

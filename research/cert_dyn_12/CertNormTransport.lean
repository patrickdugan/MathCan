import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CertDyn12

/-- Exact squared-norm remainder identity. Here c is the normalized
inner product of the center and its displacement, and r the normalized
squared displacement. The additive epsilon cancels in the square difference. -/
theorem normRemainderIdentity (s t c r : ℝ)
    (h : s^2-t^2 = 2*c+r) :
    2*t*(s-t)-2*c = r-(s-t)^2 := by
  nlinarith only [h]

/-- Conditional scaled remainder enclosure using the reverse triangle
bound. Divide by 2*t>0 to recover the unscaled remainder. -/
theorem normRemainderScaled (s t c r : ℝ)
    (h : s^2-t^2 = 2*c+r) (hr : (s-t)^2 ≤ r) :
    0 ≤ 2*t*(s-t)-2*c ∧ 2*t*(s-t)-2*c ≤ r := by
  rw [normRemainderIdentity s t c r h]
  constructor
  · exact sub_nonneg.mpr hr
  · exact sub_le_self _ (sq_nonneg _)

/-- A positive lower surrogate of a positively scaled margin proves
the original margin positive. -/
theorem clearPositiveDenominator (m b g s : ℝ)
    (hs : 0 < s) (h : b*s+g ≤ s*m) (hp : 0 < b*s+g) :
    0 < m := by
  by_contra! hn
  have hm := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs) hn
  linarith only [h,hp,hm]

/-- Carry a signed affine objective through the denominator expansion. -/
theorem transportIdentity (b g0 gd s0 ds l r : ℝ)
    (h : ds=l+r) :
    b*(s0+ds)+(g0+gd) = (b*s0+g0)+(b*l+gd)+b*r := by
  rw [h]
  ring

/-- The nonnegative denominator remainder has a sign-aware lower
contribution even when the objective coefficient is negative. -/
theorem oneSidedRemainder (b r R : ℝ)
    (hr : 0 ≤ r) (hR : r ≤ R) :
    min 0 (b*R) ≤ b*r := by
  by_cases hb : 0 ≤ b
  · exact (min_le_left _ _).trans (mul_nonneg hb hr)
  · exact (min_le_right _ _).trans
      (mul_le_mul_of_nonpos_left hR (le_of_lt (lt_of_not_ge hb)))

end CertDyn12

#print axioms CertDyn12.normRemainderIdentity
#print axioms CertDyn12.normRemainderScaled
#print axioms CertDyn12.clearPositiveDenominator
#print axioms CertDyn12.transportIdentity
#print axioms CertDyn12.oneSidedRemainder

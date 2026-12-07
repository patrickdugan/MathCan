import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CertDyn19

/-- Independent lower-bound improvements can be combined when both
apply to the same original scaled surrogate. -/
theorem combinedLower (actual c lin err sigma oldLin newLin delta smin : ℝ)
    (hactual : c+lin+err+delta*sigma ≤ actual)
    (hlin : newLin ≤ lin) (hd : 0 ≤ delta) (hs : smin ≤ sigma) :
    (c+oldLin+err)+(newLin-oldLin)+delta*smin ≤ actual := by
  have h := mul_le_mul_of_nonneg_left hs hd
  linarith only [hactual,hlin,h]

/-- A nonnegative improvement preserves an already strict certificate. -/
theorem preserveStrict (old increment : ℝ) (ho : 0 < old)
    (hi : 0 ≤ increment) : 0 < old+increment := by
  linarith only [ho,hi]

/-- Per-competitor sufficient certificates imply the label certificate
over the entire fixed objective roster. -/
theorem preserveRoster {J : Type*} (old new : J → ℝ)
    (ho : ∀ j, 0 < old j) (hn : ∀ j, old j ≤ new j) :
    ∀ j, 0 < new j := by
  intro j
  exact (ho j).trans_le (hn j)

end CertDyn19

#print axioms CertDyn19.combinedLower
#print axioms CertDyn19.preserveStrict
#print axioms CertDyn19.preserveRoster

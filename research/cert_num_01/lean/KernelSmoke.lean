import CAS
import FloatLib

namespace CertNum01

-- Documented SymLean example: verify kernel profile before extending this file.
theorem cega_smoke (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x * (1 - x) ≤ 1 / 4 := by
  cega

-- Finite integer fixture, not a theorem about packed arithmetic.
theorem dot_smoke : (3 : Int) * (-2) + (-5) * 4 + 7 * 1 = -19 := by
  decide

#print axioms cega_smoke
#print axioms dot_smoke

end CertNum01

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Omega

namespace CertDyn18

/-- Split a signed or nonnegative integer product at a radix. -/
theorem limbProduct (B ah al bh bl : ℤ) :
    (ah*B+al)*(bh*B+bl) =
      ah*bh*B^2+(ah*bl+al*bh)*B+al*bl := by
  ring

/-- A directed floor on a coarser positive integer grid never
raises the lower endpoint, including for negative values. -/
theorem floorRegrid (x k : ℤ) (hk : 0 < k) :
    (x / k)*k ≤ x := by
  have hn := Int.emod_nonneg x (ne_of_gt hk)
  have he := Int.ediv_mul_add_emod x k
  omega

/-- Ceiling is negative floor of the negative value. -/
theorem ceilRegrid (x k : ℤ) (hk : 0 < k) :
    x ≤ (-((-x)/k))*k := by
  have h := floorRegrid (-x) k hk
  calc
    x ≤ -(((-x)/k)*k) := by omega
    _ = (-((-x)/k))*k := by ring

/-- Outward regridding admits every coordinate from the original
interval; the actual coordinate can be an arbitrary real. -/
theorem outwardContainment (l u L U x : ℝ)
    (hl : L ≤ l) (hu : u ≤ U) (hx : l ≤ x ∧ x ≤ u) :
    L ≤ x ∧ x ≤ U :=
  ⟨hl.trans hx.1,hx.2.trans hu⟩

end CertDyn18

#print axioms CertDyn18.limbProduct
#print axioms CertDyn18.floorRegrid
#print axioms CertDyn18.ceilRegrid
#print axioms CertDyn18.outwardContainment

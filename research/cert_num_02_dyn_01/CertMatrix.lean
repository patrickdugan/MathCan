import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CertNum02

/-- The left defect certifies that the product is a unit in a ring admitting
summable geometric series. For finite square matrices this implies both
factors are invertible; the concrete operator-norm instance is a separate bridge. -/
theorem leftProductUnit {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    (A B : R) (h : ‖1 - B * A‖ < 1) : IsUnit (B * A) := by
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h

/-- A norm-certified error bound for a candidate B when C is the inverse of A.
Uses the left defect; no commutativity or normalization of the norm of 1. -/
theorem inverseError {R : Type*} [NormedRing R] (A B C : R) (η : ℝ)
    (hAC : A * C = 1) (hη : η < 1) (hdef : ‖1 - B * A‖ ≤ η) :
    ‖C - B‖ ≤ η / (1 - η) * ‖B‖ := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hdef
  have hid : (1 - B * A) * C = C - B := by
    rw [sub_mul, one_mul, mul_assoc, hAC, mul_one]
  have hC : ‖C‖ ≤ ‖C - B‖ + ‖B‖ := by
    simpa only [sub_add_cancel] using norm_add_le (C - B) B
  have he : ‖C - B‖ ≤ η * (‖C - B‖ + ‖B‖) := by
    calc
      _ = ‖(1 - B * A) * C‖ := by rw [hid]
      _ ≤ ‖1 - B * A‖ * ‖C‖ := norm_mul_le _ _
      _ ≤ η * ‖C‖ := mul_le_mul_of_nonneg_right hdef (norm_nonneg _)
      _ ≤ η * (‖C - B‖ + ‖B‖) := mul_le_mul_of_nonneg_left hC hη0
  have hp : 0 < 1 - η := sub_pos.mpr hη
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).2
  nlinarith only [he]

/-- Algebraic 2D LDLᵀ positive-definiteness check, useful as a small spectral
bridge. The N-dimensional executable reconstruction is separate. -/
theorem ldlt2 (l d e x y : ℝ) (hd : 0 < d) (he : 0 < e)
    (hn : x ≠ 0 ∨ y ≠ 0) :
    0 < d*x^2 + 2*d*l*x*y + (d*l^2+e)*y^2 := by
  have hid : d*x^2 + 2*d*l*x*y + (d*l^2+e)*y^2 =
      d*(x+l*y)^2 + e*y^2 := by ring
  rw [hid]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hn.resolve_right (fun h => h hy)
    have hx2 : 0 < x^2 := sq_pos_of_ne_zero hx
    simpa [hy] using mul_pos hd hx2
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (le_of_lt hd) (sq_nonneg _))
      (mul_pos he (sq_pos_of_ne_zero hy))

end CertNum02

#print axioms CertNum02.leftProductUnit
#print axioms CertNum02.inverseError
#print axioms CertNum02.ldlt2

import Mathlib

namespace MathCan.LWEALG01

/-- Multiplying each observation by a nonzero scalar preserves its zero set. -/
theorem scaled_observations_zero_iff
    {F I J K : Type*} [Field F]
    (c : I → J → F) (v : J → K → F)
    (hc : ∀ i j, c i j ≠ 0) (i₀ : I) :
    (∀ i j k, c i j * v j k = 0) ↔ (∀ j k, v j k = 0) := by
  constructor
  · intro h j k
    exact (mul_eq_zero.mp (h i₀ j k)).resolve_left (hc i₀ j)
  · intro h i j k
    rw [h j k, mul_zero]

end MathCan.LWEALG01

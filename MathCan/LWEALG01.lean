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

/-- Coordinatewise nonzero scaling preserves a map's zero fiber. -/
theorem scaled_map_zero_iff
    {F W J : Type*} [Field F]
    (c : J → F) (T : W → J → F) (hc : ∀ j, c j ≠ 0)
    (w : W) :
    (∀ j, c j * T w j = 0) ↔ (∀ j, T w j = 0) := by
  constructor
  · intro h j
    exact (mul_eq_zero.mp (h j)).resolve_left (hc j)
  · intro h j
    rw [h j, mul_zero]

#print axioms scaled_observations_zero_iff
#print axioms scaled_map_zero_iff

end MathCan.LWEALG01

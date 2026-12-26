import Lean

/-!
LTS-GYM-01. Candidate core-Lean auxiliary lemmas.
No Mathlib dependency; local kernel replay pending.
The upstream geometric and sequence targets have separate Mathlib statements.
-/
namespace MathCan.LTS

theorem affine49_recurrence (x y z c : Int)
    (h1 : y = 49 * x + c) (h2 : z = 49 * y + c) :
    z = 50 * y - 49 * x := by
  omega

theorem even_base_shift (x y : Int) (h : y = 49 * x + 864) :
    y + 18 = 49 * (x + 18) := by
  omega

theorem odd_base_shift (x y : Int) (h : y = 49 * x + 1536) :
    y + 32 = 49 * (x + 32) := by
  omega

theorem two_phase_compose (x y z : Int)
    (h1 : y = 7 * x + 94) (h2 : z = 7 * y + 206) :
    z = 49 * x + 864 := by
  omega

theorem phase_preserved (n : Nat) : (n + 6) % 6 = n % 6 := by
  omega

theorem affine_readout_recurrence (x y z c d : Int)
    (h1 : y = 49 * x + c) (h2 : z = 49 * y + c) :
    z + d = 50 * (y + d) - 49 * (x + d) := by
  omega

end MathCan.LTS

#print axioms MathCan.LTS.affine49_recurrence
#print axioms MathCan.LTS.even_base_shift
#print axioms MathCan.LTS.odd_base_shift
#print axioms MathCan.LTS.two_phase_compose
#print axioms MathCan.LTS.phase_preserved
#print axioms MathCan.LTS.affine_readout_recurrence

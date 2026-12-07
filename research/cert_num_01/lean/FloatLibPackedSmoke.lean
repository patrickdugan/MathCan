import FloatLib.Numerics.Packed.DotProof
import FloatLib.Tactic.PackedRow

open FloatLib.Numerics.Packed

namespace CertNum01
packed_row a (width := 16) (signed := false) := [4, 1, 3]
packed_row b (width := 16) (signed := false) := [2, 7, 1]

theorem packed_input_a : lanes 16 3 a = [4, 1, 3] := by decide +kernel
theorem packed_input_b : lanes 16 3 b = [2, 7, 1] := by decide +kernel
theorem packed_dot : dot 16 3 a b = 17 := by decide +kernel

#print axioms packed_input_a
#print axioms packed_input_b
#print axioms packed_dot
end CertNum01

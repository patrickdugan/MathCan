import Lean

/-! Scalar divided differences and residual-polynomial identities.
The general matrix spectral chart and integral theorems remain written proofs. -/
namespace MathCan.ResolutionTransfer.ResidualPower

def dividedSum (x y : Int) : Nat → Int
  | 0 => 0
  | k+1 => x * dividedSum x y k + y^k

theorem dividedSumTelescopes (x y : Int) (k : Nat) :
    (x-y)*dividedSum x y k = x^k-y^k := by
  induction k with
  | zero => simp [dividedSum]
  | succ k ih =>
    rw [dividedSum, Int.mul_add, Int.mul_left_comm (x-y) x, ih]
    simp only [Int.mul_sub, Int.sub_mul, Int.pow_succ,
      Int.mul_comm x (x^k), Int.mul_comm y (y^k)]
    omega

def residualSum (x : Int) : Nat → Int
  | 0 => 0
  | k+1 => 1 + (1+x)*residualSum x k

theorem residualScalarFactor (x : Int) (k : Nat) :
    x*residualSum x k = (1+x)^k-1 := by
  induction k with
  | zero => simp [residualSum]
  | succ k ih =>
    rw [residualSum, Int.mul_add, Int.mul_one, Int.mul_left_comm x (1+x), ih]
    simp only [Int.mul_sub, Int.mul_one, Int.pow_succ,
      Int.mul_comm (1+x) ((1+x)^k)]
    omega

theorem squareDividedDifference (x y : Int) :
    (x-y)*(x+y) = x*x-y*y := by
  simp only [Int.sub_mul, Int.mul_add, Int.mul_comm y x]
  omega

theorem regularDimensionBudget (d z resonant regular : Nat)
    (h : regular+z*z+resonant = d*d) :
    d*d-regular = z*z+resonant := by
  omega

theorem conjugatePairDimension (m n : Nat) :
    (m+n)*(m+n) - (m*m+n*n) = 2*m*n := by
  have h : (m+n)*(m+n) = m*m+n*n+2*m*n := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm n m, Nat.mul_assoc]
    omega
  omega

end MathCan.ResolutionTransfer.ResidualPower

#print axioms MathCan.ResolutionTransfer.ResidualPower.dividedSumTelescopes
#print axioms MathCan.ResolutionTransfer.ResidualPower.residualScalarFactor
#print axioms MathCan.ResolutionTransfer.ResidualPower.squareDividedDifference
#print axioms MathCan.ResolutionTransfer.ResidualPower.regularDimensionBudget
#print axioms MathCan.ResolutionTransfer.ResidualPower.conjugatePairDimension

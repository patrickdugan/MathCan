import Lean

/-! Scalar bilinear identities and dimension arithmetic for MCR-11.
The matrix-rank and analytic Schur reduction theorems are written separately. -/
namespace MathCan.ResolutionTransfer.Factorization

theorem bilinearExpansion (a b u v : Int) :
    (a + u) * (b + v) = a*b + u*b + a*v + u*v := by
  simp only [Int.add_mul, Int.mul_add]
  omega

theorem scalarGaugeTangent (a b x : Int) :
    (a*x)*b + a*(-(x*b)) = 0 := by
  simp only [Int.mul_assoc, Int.mul_neg]
  omega

/-- The normalized-pivot scalar instance of the Schur identity. -/
theorem normalizedSchur (r q d c v : Int) :
    r*(c-q*v) + (d+r*q)*v = r*c + d*v := by
  simp only [Int.mul_sub, Int.add_mul, Int.mul_assoc]
  omega

theorem normalizedSchurInverse (p q r s : Int) :
    (s-r*q)+r*q = s ∧ (p+q*r)-q*r = p := by
  omega

/-- Integer dimension arithmetic, conditional on the rank formulas. -/
theorem excessNullityIdentity (m n r a b : Int) :
    r*(m+n) - (m*b+n*a-a*b) - (r*(a+b)-a*b) =
      (m-a)*(r-b)+(n-b)*(r-a) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul,
    Int.mul_comm m r, Int.mul_comm n r, Int.mul_comm a r,
    Int.mul_comm b r, Int.mul_comm b a]
  omega

theorem residualWidthBudget (r a b : Nat) (h : a+b ≤ r) :
    a+b+(r-a-b) = r := by
  omega

end MathCan.ResolutionTransfer.Factorization

#print axioms MathCan.ResolutionTransfer.Factorization.bilinearExpansion
#print axioms MathCan.ResolutionTransfer.Factorization.scalarGaugeTangent
#print axioms MathCan.ResolutionTransfer.Factorization.normalizedSchur
#print axioms MathCan.ResolutionTransfer.Factorization.normalizedSchurInverse
#print axioms MathCan.ResolutionTransfer.Factorization.excessNullityIdentity
#print axioms MathCan.ResolutionTransfer.Factorization.residualWidthBudget

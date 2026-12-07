import Lean

/-! Arithmetic skeleton for the nonzero exact-fit local chart.
The real analytic comparison and matrix coordinate maps are proved separately. -/
namespace MathCan.ResolutionTransfer.NonzeroTarget

theorem firstTargetShear (T C C0 D V : Int) :
    T*C + D*V - T*(C-C0) = T*C0 + D*V := by
  simp only [Int.mul_sub]
  omega

theorem targetColumnInverse (T D V : Int) :
    (T+D*V)-D*V = T := by
  omega

theorem residualWidthShift (r a b s : Int) :
    (r-s)-(a-s)-(b-s) = r-a-b+s := by
  omega

theorem regularSquareShift (m n s a b : Int) :
    (s+a)*(s+n)+(m-a)*(s+b) =
      s*(s+m+n)+a*n+(m-a)*b := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_comm a s,
    Int.mul_comm m s]
  omega

end MathCan.ResolutionTransfer.NonzeroTarget

#print axioms MathCan.ResolutionTransfer.NonzeroTarget.firstTargetShear
#print axioms MathCan.ResolutionTransfer.NonzeroTarget.targetColumnInverse
#print axioms MathCan.ResolutionTransfer.NonzeroTarget.residualWidthShift
#print axioms MathCan.ResolutionTransfer.NonzeroTarget.regularSquareShift

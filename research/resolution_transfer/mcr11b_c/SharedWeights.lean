import Lean

/-! Arithmetic certificate skeleton for the rank-cost and shared-power
threshold formulas. The analytic integral and SVD arguments live in README. -/
namespace MathCan.ResolutionTransfer.SharedWeights

def rankCost (m r n j : Int) : Int :=
  (m-j)*(r-j)+n*j

theorem rankCostStep (m r n j : Int) :
    rankCost m r n (j+1) - rankCost m r n j =
      n-m-r+2*j+1 := by
  unfold rankCost
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
    Int.mul_one, Int.one_mul]
  omega

theorem rankCostSecondDifference (m r n j : Int) :
    (rankCost m r n (j+1+1) - rankCost m r n (j+1)) -
      (rankCost m r n (j+1) - rankCost m r n j) = 2 := by
  rw [rankCostStep, rankCostStep]
  omega

theorem weightedThresholdTie (k : Nat) (hk : 2 ≤ k) :
    3*k = 4*(k-1) ↔ k = 4 := by
  omega

theorem weightedThresholdRadial (k : Nat) (hk : 5 ≤ k) :
    3*k < 4*(k-1) := by
  omega

theorem weightedThresholdAngular (k : Nat) (h₂ : 2 ≤ k) (h₄ : k < 4) :
    4*(k-1) < 3*k := by
  omega

/-- The scalar recurrence, for the trace/determinant coefficients.
This is not yet the analytic angular-root argument. -/
def traceDet (t d : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | k+2 => t * traceDet t d (k+1) - d * traceDet t d k

theorem traceDetFour (t d : Int) :
    traceDet t d 4 = t*(t*t-d)-d*t := by
  simp [traceDet]

theorem nilpotentCoefficients (k : Nat) :
    traceDet 0 0 (k+2) = 0 := by
  simp [traceDet]

end MathCan.ResolutionTransfer.SharedWeights

#print axioms MathCan.ResolutionTransfer.SharedWeights.rankCostStep
#print axioms MathCan.ResolutionTransfer.SharedWeights.rankCostSecondDifference
#print axioms MathCan.ResolutionTransfer.SharedWeights.weightedThresholdTie
#print axioms MathCan.ResolutionTransfer.SharedWeights.weightedThresholdRadial
#print axioms MathCan.ResolutionTransfer.SharedWeights.weightedThresholdAngular
#print axioms MathCan.ResolutionTransfer.SharedWeights.traceDetFour
#print axioms MathCan.ResolutionTransfer.SharedWeights.nilpotentCoefficients

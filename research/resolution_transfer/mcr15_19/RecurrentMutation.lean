import Lean

/-! Arithmetic and literal counterexample certificates for MCR-15–19.
General matrix-rank, analytic and BCH theorems remain separate written proofs. -/
namespace MathCan.ResolutionTransfer.RecurrentMutation

def resonantRank (s t : Nat) : Nat := s*t - min s t

def jetFloor (k h : Nat) : Nat := k/h

def jetCeil (k h : Nat) : Nat := (k+h-1)/h

structure Matrix2 where
  a : Int
  b : Int
  c : Int
  d : Int

def upper (x : Int) : Matrix2 := ⟨0,x,0,0⟩
def lower (x : Int) : Matrix2 := ⟨0,0,x,0⟩

def mul2 (A B : Matrix2) : Matrix2 :=
  ⟨A.a*B.a+A.b*B.c, A.a*B.b+A.b*B.d,
    A.c*B.a+A.d*B.c, A.c*B.b+A.d*B.d⟩

def twoStepNumerator (a b x : Int) : Int := b*(a*x)

def iterateCoefficient (c : Int) : Nat → Int
  | 0 => 0
  | k+1 => iterateCoefficient c k+c

theorem resonantRankGap (s t : Nat) (h : min s t ≤ s*t) :
    resonantRank s t + min s t = s*t := by
  unfold resonantRank
  omega

theorem resonantRankNotFull (s t : Nat) (h : min s t ≤ s*t)
    (hp : 0 < min s t) :
    resonantRank s t < s*t := by
  unfold resonantRank
  omega

theorem gaugeCancellation {S : Type} (A B G Ginv : S → S)
    (h : ∀ x, Ginv (G x) = x) (x : S) :
    B (Ginv (G (A x))) = B (A x) := by
  rw [h]

theorem rankSubmodularArithmetic (rS rT rUnion rIntersection rCommon : Nat)
    (h : rS+rT = rUnion+rCommon)
    (hcap : rIntersection ≤ rCommon) :
    rUnion+rIntersection ≤ rS+rT := by
  omega

theorem commutatorEntry (x y : Int) :
    (mul2 (upper x) (lower y)).a = x*y ∧
    (mul2 (lower y) (upper x)).a = 0 := by
  simp [mul2, upper, lower]

theorem coefficientStep (c : Int) (k : Nat) :
    iterateCoefficient c (k+1) = iterateCoefficient c k+c := by
  rfl

theorem jordan1 :
    resonantRank 2 1 = 1 ∧
    resonantRank 2 1 ≠ 2 := by
  decide

theorem jet1 :
    jetFloor 3 2 = 1 ∧
    jetCeil 3 2 = 2 ∧
    jetFloor 3 2 ≠ jetCeil 3 2 := by
  decide

theorem commutator1 :
    (mul2 (upper 1) (lower 1)).a = 1 ∧
    (mul2 (lower 1) (upper 1)).a = 0 ∧
    (mul2 (upper 1) (lower 1)).a ≠ (mul2 (lower 1) (upper 1)).a := by
  decide

theorem observation1 :
    twoStepNumerator 1 1 1 * 2 = twoStepNumerator 2 1 1 ∧
    (1 : Int) * 1 ≠ 2 * 1 := by
  decide

theorem parabolic1 :
    iterateCoefficient 1 2 = 2 ∧
    iterateCoefficient 1 2 ≠ 1 := by
  decide

theorem jordan2 :
    resonantRank 3 2 = 4 ∧
    resonantRank 3 2 ≠ 6 := by
  decide

theorem jet2 :
    jetFloor 4 3 = 1 ∧
    jetCeil 4 3 = 2 ∧
    jetFloor 4 3 ≠ jetCeil 4 3 := by
  decide

theorem commutator2 :
    (mul2 (upper 2) (lower 3)).a = 6 ∧
    (mul2 (lower 3) (upper 2)).a = 0 ∧
    (mul2 (upper 2) (lower 3)).a ≠ (mul2 (lower 3) (upper 2)).a := by
  decide

theorem observation2 :
    twoStepNumerator 1 1 2 * 3 = twoStepNumerator 3 1 2 ∧
    (1 : Int) * 2 ≠ 3 * 2 := by
  decide

theorem parabolic2 :
    iterateCoefficient 2 3 = 6 ∧
    iterateCoefficient 2 3 ≠ 2 := by
  decide

theorem jordan3 :
    resonantRank 4 3 = 9 ∧
    resonantRank 4 3 ≠ 12 := by
  decide

theorem jet3 :
    jetFloor 5 4 = 1 ∧
    jetCeil 5 4 = 2 ∧
    jetFloor 5 4 ≠ jetCeil 5 4 := by
  decide

theorem commutator3 :
    (mul2 (upper 3) (lower 5)).a = 15 ∧
    (mul2 (lower 5) (upper 3)).a = 0 ∧
    (mul2 (upper 3) (lower 5)).a ≠ (mul2 (lower 5) (upper 3)).a := by
  decide

theorem observation3 :
    twoStepNumerator 1 1 3 * 4 = twoStepNumerator 4 1 3 ∧
    (1 : Int) * 3 ≠ 4 * 3 := by
  decide

theorem parabolic3 :
    iterateCoefficient 3 4 = 12 ∧
    iterateCoefficient 3 4 ≠ 3 := by
  decide

theorem jordan4 :
    resonantRank 2 4 = 6 ∧
    resonantRank 2 4 ≠ 8 := by
  decide

theorem jet4 :
    jetFloor 5 2 = 2 ∧
    jetCeil 5 2 = 3 ∧
    jetFloor 5 2 ≠ jetCeil 5 2 := by
  decide

theorem commutator4 :
    (mul2 (upper 4) (lower 7)).a = 28 ∧
    (mul2 (lower 7) (upper 4)).a = 0 ∧
    (mul2 (upper 4) (lower 7)).a ≠ (mul2 (lower 7) (upper 4)).a := by
  decide

theorem observation4 :
    twoStepNumerator 1 1 4 * 5 = twoStepNumerator 5 1 4 ∧
    (1 : Int) * 4 ≠ 5 * 4 := by
  decide

theorem parabolic4 :
    iterateCoefficient 4 5 = 20 ∧
    iterateCoefficient 4 5 ≠ 4 := by
  decide

theorem jordan5 :
    resonantRank 3 1 = 2 ∧
    resonantRank 3 1 ≠ 3 := by
  decide

theorem jet5 :
    jetFloor 7 3 = 2 ∧
    jetCeil 7 3 = 3 ∧
    jetFloor 7 3 ≠ jetCeil 7 3 := by
  decide

theorem commutator5 :
    (mul2 (upper 5) (lower 9)).a = 45 ∧
    (mul2 (lower 9) (upper 5)).a = 0 ∧
    (mul2 (upper 5) (lower 9)).a ≠ (mul2 (lower 9) (upper 5)).a := by
  decide

theorem observation5 :
    twoStepNumerator 1 1 5 * 6 = twoStepNumerator 6 1 5 ∧
    (1 : Int) * 5 ≠ 6 * 5 := by
  decide

theorem parabolic5 :
    iterateCoefficient 5 6 = 30 ∧
    iterateCoefficient 5 6 ≠ 5 := by
  decide

theorem jordan6 :
    resonantRank 4 2 = 6 ∧
    resonantRank 4 2 ≠ 8 := by
  decide

theorem jet6 :
    jetFloor 9 4 = 2 ∧
    jetCeil 9 4 = 3 ∧
    jetFloor 9 4 ≠ jetCeil 9 4 := by
  decide

theorem commutator6 :
    (mul2 (upper 6) (lower 11)).a = 66 ∧
    (mul2 (lower 11) (upper 6)).a = 0 ∧
    (mul2 (upper 6) (lower 11)).a ≠ (mul2 (lower 11) (upper 6)).a := by
  decide

theorem observation6 :
    twoStepNumerator 1 1 6 * 7 = twoStepNumerator 7 1 6 ∧
    (1 : Int) * 6 ≠ 7 * 6 := by
  decide

theorem parabolic6 :
    iterateCoefficient 6 7 = 42 ∧
    iterateCoefficient 6 7 ≠ 6 := by
  decide

theorem jordan7 :
    resonantRank 2 3 = 4 ∧
    resonantRank 2 3 ≠ 6 := by
  decide

theorem jet7 :
    jetFloor 7 2 = 3 ∧
    jetCeil 7 2 = 4 ∧
    jetFloor 7 2 ≠ jetCeil 7 2 := by
  decide

theorem commutator7 :
    (mul2 (upper 7) (lower 13)).a = 91 ∧
    (mul2 (lower 13) (upper 7)).a = 0 ∧
    (mul2 (upper 7) (lower 13)).a ≠ (mul2 (lower 13) (upper 7)).a := by
  decide

theorem observation7 :
    twoStepNumerator 1 1 7 * 8 = twoStepNumerator 8 1 7 ∧
    (1 : Int) * 7 ≠ 8 * 7 := by
  decide

theorem parabolic7 :
    iterateCoefficient 7 8 = 56 ∧
    iterateCoefficient 7 8 ≠ 7 := by
  decide

theorem jordan8 :
    resonantRank 3 4 = 9 ∧
    resonantRank 3 4 ≠ 12 := by
  decide

theorem jet8 :
    jetFloor 10 3 = 3 ∧
    jetCeil 10 3 = 4 ∧
    jetFloor 10 3 ≠ jetCeil 10 3 := by
  decide

theorem commutator8 :
    (mul2 (upper 8) (lower 15)).a = 120 ∧
    (mul2 (lower 15) (upper 8)).a = 0 ∧
    (mul2 (upper 8) (lower 15)).a ≠ (mul2 (lower 15) (upper 8)).a := by
  decide

theorem observation8 :
    twoStepNumerator 1 1 8 * 9 = twoStepNumerator 9 1 8 ∧
    (1 : Int) * 8 ≠ 9 * 8 := by
  decide

theorem parabolic8 :
    iterateCoefficient 8 9 = 72 ∧
    iterateCoefficient 8 9 ≠ 8 := by
  decide

end MathCan.ResolutionTransfer.RecurrentMutation

#print axioms MathCan.ResolutionTransfer.RecurrentMutation.resonantRankGap
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.resonantRankNotFull
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.gaugeCancellation
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.rankSubmodularArithmetic
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.commutatorEntry
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.coefficientStep
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jordan1
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jet1
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.commutator1
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.observation1
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.parabolic1
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jordan2
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jet2
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.commutator2
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.observation2
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.parabolic2
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jordan3
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jet3
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.commutator3
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.observation3
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.parabolic3
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jordan4
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jet4
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.commutator4
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.observation4
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.parabolic4
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jordan5
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jet5
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.commutator5
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.observation5
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.parabolic5
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jordan6
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jet6
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.commutator6
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.observation6
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.parabolic6
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jordan7
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jet7
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.commutator7
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.observation7
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.parabolic7
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jordan8
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.jet8
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.commutator8
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.observation8
#print axioms MathCan.ResolutionTransfer.RecurrentMutation.parabolic8

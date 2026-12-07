import Lean

/-! Closed integer spectral-count tasks, generated independently of the sampled
matrix fixtures. These check arithmetic only, not the general matrix theorem. -/
namespace MathCan.ResolutionTransfer.ResidualPower.Finite

def activeEntry (k : Nat) (x y : Int) : Bool :=
  if x = y then decide (x ≠ 0) else decide (x^k ≠ y^k)

def spectralRank (k : Nat) (xs : List Int) : Nat :=
  (xs.map (fun x => (xs.filter (fun y => activeEntry k x y)).length)).foldl (·+·) 0

def zeroBlock (xs : List Int) : Nat :=
  (xs.filter (fun x => decide (x = 0))).length

def resonanceCount (k : Nat) (xs : List Int) : Nat :=
  (xs.map (fun x => (xs.filter (fun y => decide (x ≠ y ∧ x^k = y^k))).length)).foldl (·+·) 0

theorem case01 :
    spectralRank 2 [-2, 0, -1] = 8 ∧
    zeroBlock [-2, 0, -1] = 1 ∧
    resonanceCount 2 [-2, 0, -1] = 0 := by
  decide

theorem case02 :
    spectralRank 2 [1, -2, 2, -2] = 12 ∧
    zeroBlock [1, -2, 2, -2] = 0 ∧
    resonanceCount 2 [1, -2, 2, -2] = 4 := by
  decide

theorem case03 :
    spectralRank 2 [-1, 1, 0, 1, -1] = 16 ∧
    zeroBlock [-1, 1, 0, 1, -1] = 1 ∧
    resonanceCount 2 [-1, 1, 0, 1, -1] = 8 := by
  decide

theorem case04 :
    spectralRank 2 [2, -1, -2, -1, 2, 2] = 30 ∧
    zeroBlock [2, -1, -2, -1, 2, 2] = 0 ∧
    resonanceCount 2 [2, -1, -2, -1, 2, 2] = 6 := by
  decide

theorem case05 :
    spectralRank 3 [0, 2, 1] = 8 ∧
    zeroBlock [0, 2, 1] = 1 ∧
    resonanceCount 3 [0, 2, 1] = 0 := by
  decide

theorem case06 :
    spectralRank 3 [-2, 0, -1, 0] = 12 ∧
    zeroBlock [-2, 0, -1, 0] = 2 ∧
    resonanceCount 3 [-2, 0, -1, 0] = 0 := by
  decide

theorem case07 :
    spectralRank 3 [1, -2, 2, -2, 1] = 25 ∧
    zeroBlock [1, -2, 2, -2, 1] = 0 ∧
    resonanceCount 3 [1, -2, 2, -2, 1] = 0 := by
  decide

theorem case08 :
    spectralRank 3 [-1, 1, 0, 1, -1, -1] = 35 ∧
    zeroBlock [-1, 1, 0, 1, -1, -1] = 1 ∧
    resonanceCount 3 [-1, 1, 0, 1, -1, -1] = 0 := by
  decide

theorem case09 :
    spectralRank 4 [2, -1, -2] = 7 ∧
    zeroBlock [2, -1, -2] = 0 ∧
    resonanceCount 4 [2, -1, -2] = 2 := by
  decide

theorem case10 :
    spectralRank 4 [0, 2, 1, 2] = 15 ∧
    zeroBlock [0, 2, 1, 2] = 1 ∧
    resonanceCount 4 [0, 2, 1, 2] = 0 := by
  decide

theorem case11 :
    spectralRank 4 [-2, 0, -1, 0, -2] = 21 ∧
    zeroBlock [-2, 0, -1, 0, -2] = 2 ∧
    resonanceCount 4 [-2, 0, -1, 0, -2] = 0 := by
  decide

theorem case12 :
    spectralRank 4 [1, -2, 2, -2, 1, 1] = 32 ∧
    zeroBlock [1, -2, 2, -2, 1, 1] = 0 ∧
    resonanceCount 4 [1, -2, 2, -2, 1, 1] = 4 := by
  decide

theorem case13 :
    spectralRank 5 [-1, 1, 0] = 8 ∧
    zeroBlock [-1, 1, 0] = 1 ∧
    resonanceCount 5 [-1, 1, 0] = 0 := by
  decide

theorem case14 :
    spectralRank 5 [2, -1, -2, -1] = 16 ∧
    zeroBlock [2, -1, -2, -1] = 0 ∧
    resonanceCount 5 [2, -1, -2, -1] = 0 := by
  decide

theorem case15 :
    spectralRank 5 [0, 2, 1, 2, 0] = 21 ∧
    zeroBlock [0, 2, 1, 2, 0] = 2 ∧
    resonanceCount 5 [0, 2, 1, 2, 0] = 0 := by
  decide

theorem case16 :
    spectralRank 5 [-2, 0, -1, 0, -2, -2] = 32 ∧
    zeroBlock [-2, 0, -1, 0, -2, -2] = 2 ∧
    resonanceCount 5 [-2, 0, -1, 0, -2, -2] = 0 := by
  decide

theorem case17 :
    spectralRank 6 [1, -2, 2] = 7 ∧
    zeroBlock [1, -2, 2] = 0 ∧
    resonanceCount 6 [1, -2, 2] = 2 := by
  decide

theorem case18 :
    spectralRank 6 [-1, 1, 0, 1] = 11 ∧
    zeroBlock [-1, 1, 0, 1] = 1 ∧
    resonanceCount 6 [-1, 1, 0, 1] = 4 := by
  decide

theorem case19 :
    spectralRank 6 [2, -1, -2, -1, 2] = 21 ∧
    zeroBlock [2, -1, -2, -1, 2] = 0 ∧
    resonanceCount 6 [2, -1, -2, -1, 2] = 4 := by
  decide

theorem case20 :
    spectralRank 6 [0, 2, 1, 2, 0, 0] = 27 ∧
    zeroBlock [0, 2, 1, 2, 0, 0] = 3 ∧
    resonanceCount 6 [0, 2, 1, 2, 0, 0] = 0 := by
  decide

theorem case21 :
    spectralRank 7 [-2, 0, -1] = 8 ∧
    zeroBlock [-2, 0, -1] = 1 ∧
    resonanceCount 7 [-2, 0, -1] = 0 := by
  decide

theorem case22 :
    spectralRank 7 [1, -2, 2, -2] = 16 ∧
    zeroBlock [1, -2, 2, -2] = 0 ∧
    resonanceCount 7 [1, -2, 2, -2] = 0 := by
  decide

theorem case23 :
    spectralRank 7 [-1, 1, 0, 1, -1] = 24 ∧
    zeroBlock [-1, 1, 0, 1, -1] = 1 ∧
    resonanceCount 7 [-1, 1, 0, 1, -1] = 0 := by
  decide

theorem case24 :
    spectralRank 7 [2, -1, -2, -1, 2, 2] = 36 ∧
    zeroBlock [2, -1, -2, -1, 2, 2] = 0 ∧
    resonanceCount 7 [2, -1, -2, -1, 2, 2] = 0 := by
  decide

end MathCan.ResolutionTransfer.ResidualPower.Finite

#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case01
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case02
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case03
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case04
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case05
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case06
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case07
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case08
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case09
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case10
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case11
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case12
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case13
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case14
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case15
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case16
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case17
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case18
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case19
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case20
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case21
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case22
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case23
#print axioms MathCan.ResolutionTransfer.ResidualPower.Finite.case24

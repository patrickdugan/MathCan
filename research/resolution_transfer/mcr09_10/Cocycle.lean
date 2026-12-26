import Lean

/-! Integer additive path identities underlying finite cocycle certificates.
Reduction modulo a prime preserves the equalities. The simplicial homology
and forest existence theorems remain separate formalization obligations. -/
namespace MathCan.ResolutionTransfer.Cocycle

def endpoint {V : Type} (u : V) : List V → V
  | [] => u
  | v :: vs => endpoint v vs

def pathSum {V : Type} (a : V → V → Int) (u : V) : List V → Int
  | [] => 0
  | v :: vs => a u v + pathSum a v vs

def coboundary {V : Type} (f : V → Int) (u v : V) : Int :=
  f v - f u

def defect {V : Type} (a : V → V → Int) (u v w : V) : Int :=
  a v w - a u w + a u v

theorem triangleCoboundary {V : Type} (f : V → Int) (u v w : V) :
    defect (coboundary f) u v w = 0 := by
  unfold defect coboundary
  omega

theorem triangleGauge {V : Type} (a : V → V → Int) (f : V → Int)
    (u v w : V) :
    defect (fun x y => a x y + coboundary f x y) u v w =
      defect a u v w := by
  simp only [defect, coboundary]
  omega

theorem pathCoboundary {V : Type} (f : V → Int) (u : V) (vs : List V) :
    pathSum (coboundary f) u vs = f (endpoint u vs) - f u := by
  induction vs generalizing u with
  | nil => simp [pathSum, endpoint]
  | cons v vs ih =>
    simp only [pathSum, endpoint, ih, coboundary]
    omega

theorem closedPathCoboundary {V : Type} (f : V → Int) (u : V)
    (vs : List V) (h : endpoint u vs = u) :
    pathSum (coboundary f) u vs = 0 := by
  rw [pathCoboundary, h]
  omega

theorem pathGauge {V : Type} (a : V → V → Int) (f : V → Int)
    (u : V) (vs : List V) :
    pathSum (fun x y => a x y + coboundary f x y) u vs =
      pathSum a u vs + (f (endpoint u vs) - f u) := by
  induction vs generalizing u with
  | nil => simp [pathSum, endpoint]
  | cons v vs ih =>
    simp only [pathSum, endpoint]
    rw [ih v]
    simp only [coboundary]
    omega

theorem closedPathGauge {V : Type} (a : V → V → Int) (f : V → Int)
    (u : V) (vs : List V) (h : endpoint u vs = u) :
    pathSum (fun x y => a x y + coboundary f x y) u vs =
      pathSum a u vs := by
  rw [pathGauge, h]
  omega

theorem modularClosedPathGauge {V : Type} (a : V → V → Int)
    (f : V → Int) (u : V) (vs : List V) (p : Int)
    (h : endpoint u vs = u) :
    pathSum (fun x y => a x y + coboundary f x y) u vs % p =
      pathSum a u vs % p :=
  congrArg (fun z : Int => z % p) (closedPathGauge a f u vs h)

theorem nonzeroCycleObstructsPotential {V : Type} (a : V → V → Int)
    (u : V) (vs : List V) (h : endpoint u vs = u)
    (hn : pathSum a u vs ≠ 0) :
    ¬ ∃ f : V → Int, a = coboundary f := by
  rintro ⟨f, hf⟩
  apply hn
  rw [hf]
  exact closedPathCoboundary f u vs h

end MathCan.ResolutionTransfer.Cocycle

#print axioms MathCan.ResolutionTransfer.Cocycle.triangleCoboundary
#print axioms MathCan.ResolutionTransfer.Cocycle.triangleGauge
#print axioms MathCan.ResolutionTransfer.Cocycle.pathCoboundary
#print axioms MathCan.ResolutionTransfer.Cocycle.closedPathCoboundary
#print axioms MathCan.ResolutionTransfer.Cocycle.pathGauge
#print axioms MathCan.ResolutionTransfer.Cocycle.closedPathGauge
#print axioms MathCan.ResolutionTransfer.Cocycle.modularClosedPathGauge
#print axioms MathCan.ResolutionTransfer.Cocycle.nonzeroCycleObstructsPotential

import Lean

/-! Small exact certificates for the written MCR-11D/E/F theorems.
These do not formalize real matrix orbit theory or singular integration. -/
namespace MathCan.ResolutionTransfer.Jordan

def iter {S : Type} (f : S → S) : Nat → S → S
  | 0, x => x
  | n+1, x => f (iter f n x)

theorem latentIter {S T : Type} (u : T → S) (v : S → T)
    (k : Nat) (x : S) :
    iter (fun y => u (v y)) (k+1) x =
      u (iter (fun y => v (u y)) k (v x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change u (v (iter (fun y => u (v y)) (k+1) x)) =
      u (v (u (iter (fun y => v (u y)) k (v x))))
    rw [ih]

theorem nonzeroWordBound (h j k : Nat) (hh : 0 < h)
    (hj : j ≤ k) (runs : k-j ≤ (j+1)*(h-1)) :
    k < (j+1)*h := by
  have hp : h-1+1 = h := by omega
  have hm := congrArg (fun n : Nat => (j+1)*n) hp
  simp only [Nat.mul_add, Nat.mul_one] at hm
  omega

theorem jetLowerOrder (h j k : Nat) (hh : 0 < h)
    (hj : j ≤ k) (runs : k-j ≤ (j+1)*(h-1)) :
    k/h ≤ j := by
  have hb := nonzeroWordBound h j k hh hj runs
  have hd : k/h < j+1 := (Nat.div_lt_iff_lt_mul hh).mpr hb
  omega

theorem diagonalCount (s t k : Nat) (ht : t ≤ k) :
    s-(k-t) = s+t-k := by
  omega

theorem noDiagonalAfterTwiceIndex (s t h k : Nat)
    (hs : s ≤ h) (ht : t ≤ h) (hk : 2*h ≤ k) :
    s+t-k = 0 := by
  omega

theorem companionThree (c b₁ b₂ : Int) :
    c*(b₂-c*(b₁-c*c)) =
      c*b₂-c*(c*b₁)+c*(c*(c*c)) := by
  simp only [Int.mul_sub]
  omega

theorem sharedPowerScalar (x y : Int) (k : Nat) :
    (x*y)^(k+1) = (x*y)^k*(x*y) := by
  rw [Int.pow_succ]

end MathCan.ResolutionTransfer.Jordan

#print axioms MathCan.ResolutionTransfer.Jordan.latentIter
#print axioms MathCan.ResolutionTransfer.Jordan.nonzeroWordBound
#print axioms MathCan.ResolutionTransfer.Jordan.jetLowerOrder
#print axioms MathCan.ResolutionTransfer.Jordan.diagonalCount
#print axioms MathCan.ResolutionTransfer.Jordan.noDiagonalAfterTwiceIndex
#print axioms MathCan.ResolutionTransfer.Jordan.companionThree
#print axioms MathCan.ResolutionTransfer.Jordan.sharedPowerScalar

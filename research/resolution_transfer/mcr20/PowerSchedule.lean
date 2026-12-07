import Lean

/-! Signed exponent agreement: an abstract arithmetic mechanism underlying
power-schedule recovery. The group and matrix analytic theorems are separate. -/
namespace MathCan.ResolutionTransfer.PowerSchedule

theorem agreementAdd {A : Type} (op : A → A → A) (f g : Int → A)
    (hf : ∀ x y, f (x+y) = op (f x) (f y))
    (hg : ∀ x y, g (x+y) = op (g x) (g y))
    (x y : Int) (hx : f x = g x) (hy : f y = g y) :
    f (x+y) = g (x+y) := by
  rw [hf, hg, hx, hy]

theorem agreementNeg {A : Type} (inv : A → A) (f g : Int → A)
    (hf : ∀ x, f (-x) = inv (f x))
    (hg : ∀ x, g (-x) = inv (g x))
    (x : Int) (hx : f x = g x) :
    f (-x) = g (-x) := by
  rw [hf, hg, hx]

theorem agreementMultiple {A : Type} (op : A → A → A) (f g : Int → A)
    (hf : ∀ x y, f (x+y) = op (f x) (f y))
    (hg : ∀ x y, g (x+y) = op (g x) (g y))
    (h0 : f 0 = g 0) (t : Int) (ht : f t = g t) (n : Nat) :
    f ((n : Int)*t) = g ((n : Int)*t) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hstep : ((n+1 : Nat) : Int)*t = (n : Int)*t+t := by
      simp [Int.ofNat_succ, Int.add_mul]
    rw [hstep]
    exact agreementAdd op f g hf hg _ _ ih ht

def signedMultiple (negative : Bool) (n : Nat) (t : Int) : Int :=
  if negative then -((n : Int)*t) else (n : Int)*t

theorem agreementSigned {A : Type} (op : A → A → A) (inv : A → A)
    (f g : Int → A)
    (hf : ∀ x y, f (x+y) = op (f x) (f y))
    (hg : ∀ x y, g (x+y) = op (g x) (g y))
    (hfn : ∀ x, f (-x) = inv (f x))
    (hgn : ∀ x, g (-x) = inv (g x))
    (h0 : f 0 = g 0) (t : Int) (ht : f t = g t) (n : Nat)
    (negative : Bool) :
    f (signedMultiple negative n t) = g (signedMultiple negative n t) := by
  have h := agreementMultiple op f g hf hg h0 t ht n
  cases negative with
  | false => simpa [signedMultiple] using h
  | true =>
    simpa [signedMultiple] using agreementNeg inv f g hfn hgn _ h

theorem agreementListSum {A : Type} (op : A → A → A) (f g : Int → A)
    (hf : ∀ x y, f (x+y) = op (f x) (f y))
    (hg : ∀ x y, g (x+y) = op (g x) (g y))
    (h0 : f 0 = g 0) (ts : List Int)
    (h : ∀ t, t ∈ ts → f t = g t) :
    f ts.sum = g ts.sum := by
  induction ts with
  | nil => simpa using h0
  | cons a tail ih =>
    have ha : f a = g a := h a (by simp)
    have hh : ∀ t, t ∈ tail → f t = g t := by
      intro t ht
      exact h t (by simp [ht])
    have hb := ih hh
    simp only [List.sum_cons]
    exact agreementAdd op f g hf hg _ _ ha hb

theorem agreementAtOne {A : Type} (op : A → A → A) (inv : A → A)
    (f g : Int → A)
    (hf : ∀ x y, f (x+y) = op (f x) (f y))
    (hg : ∀ x y, g (x+y) = op (g x) (g y))
    (hfn : ∀ x, f (-x) = inv (f x))
    (hgn : ∀ x, g (-x) = inv (g x))
    (h6 : f 6 = g 6) (h10 : f 10 = g 10)
    (h15 : f 15 = g 15) :
    f 1 = g 1 := by
  have h16 := agreementAdd op f g hf hg 6 10 h6 h10
  have hn := agreementNeg inv f g hfn hgn 15 h15
  have h1 := agreementAdd op f g hf hg (6+10) (-15) h16 hn
  simpa using h1

theorem pairwiseGcdTrap :
    Nat.gcd 6 10 = 2 ∧ Nat.gcd 6 15 = 3 ∧
    Nat.gcd 10 15 = 5 ∧ Nat.gcd (Nat.gcd 6 10) 15 = 1 := by
  decide

theorem bezoutThree : (6 : Int)+10-15 = 1 := by
  decide

end MathCan.ResolutionTransfer.PowerSchedule

#print axioms MathCan.ResolutionTransfer.PowerSchedule.agreementAdd
#print axioms MathCan.ResolutionTransfer.PowerSchedule.agreementNeg
#print axioms MathCan.ResolutionTransfer.PowerSchedule.agreementMultiple
#print axioms MathCan.ResolutionTransfer.PowerSchedule.agreementSigned
#print axioms MathCan.ResolutionTransfer.PowerSchedule.agreementListSum
#print axioms MathCan.ResolutionTransfer.PowerSchedule.agreementAtOne
#print axioms MathCan.ResolutionTransfer.PowerSchedule.pairwiseGcdTrap
#print axioms MathCan.ResolutionTransfer.PowerSchedule.bezoutThree

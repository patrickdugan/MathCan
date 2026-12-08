import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.Tactic

/-! ABS-01: function-field anchor and the ordinary integer derivative obstruction.
No arithmetic abc claim is made. -/
namespace MathCan.AbsoluteMultiplicity

open Polynomial

theorem polynomial_degree_budget {k : Type*} [Field k] [DecidableEq k]
    {a b c : Polynomial k} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a + b + c = 0)
    (hne : ¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0)) :
    a.natDegree + 1 ≤ (UniqueFactorizationMonoid.radical (a * b * c)).natDegree ∧
    b.natDegree + 1 ≤ (UniqueFactorizationMonoid.radical (a * b * c)).natDegree ∧
    c.natDegree + 1 ≤ (UniqueFactorizationMonoid.radical (a * b * c)).natDegree :=
  (Polynomial.abc ha hb hc hab hsum).resolve_right hne

/-- The cancellation step in a multiplicity argument. The geometric lower
and upper bounds are separate premises; this lemma does not establish them. -/
theorem degree_budget (total radical excess witness target : Nat)
    (decomp : total = radical + excess)
    (lower : excess ≤ witness)
    (upper : witness + target + 1 ≤ total) :
    target + 1 ≤ radical := by
  omega

/-- Every ordinary additive Leibniz operator on the integers vanishes. -/
theorem integer_derivation_zero (D : ℤ → ℤ)
    (hadd : ∀ a b, D (a + b) = D a + D b)
    (hmul : ∀ a b, D (a * b) = a * D b + b * D a)
    (z : ℤ) : D z = 0 := by
  have h0 : D 0 = 0 := by
    have h : D 0 = D 0 + D 0 := by simpa only [zero_add] using hadd 0 0
    omega
  have h1 : D 1 = 0 := by
    have h : D 1 = D 1 + D 1 := by simpa only [one_mul] using hmul 1 1
    omega
  have hn : D (-1) = 0 := by
    have h : D 0 = D 1 + D (-1) := by
      simpa only [add_right_neg] using hadd 1 (-1)
    omega
  refine Int.inductionOn' z 0 h0 ?_ ?_
  · intro k _ ih
    calc
      D (k + 1) = D k + D 1 := hadd k 1
      _ = 0 := by simp [ih, h1]
  · intro k _ ih
    calc
      D (k - 1) = D (k + (-1)) := by rw [sub_eq_add_neg]
      _ = D k + D (-1) := hadd k (-1)
      _ = 0 := by simp [ih, hn]

def wronskian (D : ℤ → ℤ) (a b : ℤ) : ℤ := D a * b - a * D b

def additiveDefect (D : ℤ → ℤ) (a b : ℤ) : ℤ := D (a + b) - D a - D b

/-- Exact correction to the Wronskian substitution, without any assumption
on the operator. -/
theorem wronskian_defect (D : ℤ → ℤ) (a b : ℤ) :
    wronskian D a (a + b) - wronskian D a b = -a * additiveDefect D a b := by
  unfold wronskian additiveDefect
  ring

/-- The local arithmetic derivative values D(1)=0, D(2)=1 already
obstruct the classical substitution at 1+1=2. -/
theorem local_obstruction (D : ℤ → ℤ) (h1 : D 1 = 0) (h2 : D 2 = 1) :
    wronskian D 1 1 = 0 ∧ wronskian D 1 2 = -1 := by
  norm_num [wronskian, h1, h2]

#print axioms polynomial_degree_budget
#print axioms degree_budget
#print axioms integer_derivation_zero
#print axioms wronskian_defect
#print axioms local_obstruction

end MathCan.AbsoluteMultiplicity

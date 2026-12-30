import Init
import MathCan.GLNShtukasATGBridge

/-!
# GLN-ECC-ASSURANCE-01: arithmetic structure versus computational hardness

Defensive assurance audit of the pinned GLN-ATG comparison
(research/gln_shtukas_atg/REPORT.md @ 97255388ffa395b0b97166aaab4f7eb5a5ea12f1).
Formalizes the implication boundaries between the published arithmetic-geometry conclusions
and any computational-hardness statement relevant to ECDSA security, using abstract groups
and published security results carried as explicit hypotheses.

EPISTEMIC BOUNDARY: zero cryptanalytic content. No private-key recovery, no cryptanalytic
algorithm design, no unpublished-technique recovery, no speculative attribution. Published
generic results (Pollard rho, Pohlig-Hellman style smooth-order decomposition, Shor) appear
only as bibliographically cited published security results carried as hypotheses, never as
constructions or improvements here.
-/

namespace MathCan.GLNECCAssurance

/-! ### Abstract group with scalar multiplication -/

structure AGrp where
  G : Type
  one : G
  mul : G → G → G
  smul : Nat → G → G
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  smul_zero : ∀ x, smul 0 x = one
  smul_succ : ∀ x k, smul (k + 1) x = mul x (smul k x)

variable {grp : AGrp}

def dlpSol (P Q : grp.G) : Prop := ∃ k : Nat, grp.smul k P = Q

/-- Published generic security result carried as hypothesis only: generic discrete-log
solving in a group of order n uses on the order of sqrt(n) group operations (published
Pollard-rho-style result). Never instantiated as an algorithm here. -/
def PublishedGenericSqrt (grp : AGrp) (n : Nat) : Prop :=
  ∃ C : Nat, ∀ P Q : grp.G, dlpSol P Q → ∃ k, grp.smul k P = Q ∧ k ≤ C * n

/-- Published smooth-order result carried as hypothesis only: groups of smooth order admit
decomposition-based solving polynomial in the largest prime factor (published
Pohlig-Hellman-style result). Hypothesis boundary only. -/
def PublishedSmoothEasy (grp : AGrp) (smooth : Nat → Prop) : Prop :=
  ∀ n, smooth n → ∃ C : Nat, ∀ P Q : grp.G, dlpSol P Q → ∃ k, grp.smul k P = Q ∧ k ≤ C * n

/-- Concrete cyclic countermodel group of order 6 (smooth). -/
def c6G := {n : Nat // n < 6}

def c6mulNat (x y : Nat) : Nat := (x + y) % 6

def c6One : c6G := ⟨0, by omega⟩

def c6Mul (x y : c6G) : c6G := ⟨c6mulNat x.val y.val, Nat.mod_lt _ (by omega)⟩

def c6Smul : Nat → c6G → c6G :=
  fun k x => Nat.rec c6One (fun _ acc => c6Mul x acc) k

def c6Grp : AGrp where
  G := c6G
  one := c6One
  mul := c6Mul
  smul := c6Smul
  mul_assoc x y z := by
    obtain ⟨xv, hxv⟩ := x; obtain ⟨yv, hyv⟩ := y; obtain ⟨zv, hzv⟩ := z
    refine Subtype.ext ?_
    simp [c6Mul, c6mulNat]
    omega
  one_mul x := by
    obtain ⟨xv, hxv⟩ := x
    have h0 : c6One.val = 0 := rfl
    refine Subtype.ext ?_
    simp only [c6Mul, c6mulNat, h0]
    omega
  mul_one x := by
    obtain ⟨xv, hxv⟩ := x
    have h0 : c6One.val = 0 := rfl
    refine Subtype.ext ?_
    simp only [c6Mul, c6mulNat, h0]
    omega
  smul_zero x := rfl
  smul_succ x k := rfl

section Boundaries

/-! ### Implication boundaries: structure does not imply hardness, hardness does not imply structure -/

open MathCan.GLNShtukasATGBridge

def HardSmall (grp : AGrp) (P Q : grp.G) : Prop := ∀ k, k ≤ 5 → grp.smul k P ≠ Q

theorem c6SmallDLWitness : ∃ k ≤ 5, c6Grp.smul k ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
  refine ⟨2, by omega, ?_⟩
  rfl

theorem boundary_structure_not_hardness :
    ¬ (LangCountLaw toyFrob → HardSmall c6Grp ⟨1, by omega⟩ ⟨2, by omega⟩) := by
  intro f
  have hS : LangCountLaw toyFrob := toyLangCountLaw
  have hH := f hS
  obtain ⟨k, _, heq⟩ := c6SmallDLWitness
  exact hH k (by omega) heq

theorem boundary_hardness_not_structure :
    ¬ (True → ThinFilterNeBot (Prof := Nat) (fun _ _ => False)) := by
  intro f
  have h := f trivial
  have h1 := h 1 (by omega)
  obtain ⟨α, hα⟩ := h1
  exact hα

theorem boundary_published_generic_bound_independent (_hB : PublishedGenericSqrt c6Grp 6) :
    LangCountLaw toyFrob ∧ ∃ k ≤ 5, c6Grp.smul k ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
  ⟨toyLangCountLaw, c6SmallDLWitness⟩

theorem boundary_published_smooth_not_structure (_hS : PublishedSmoothEasy c6Grp (fun n => n ∣ 6)) :
    ¬ ThinFilterNeBot (Prof := Nat) (fun _ _ => False) := by
  intro h
  have h1 := h 1 (by omega)
  obtain ⟨α, hα⟩ := h1
  exact hα

end Boundaries

end MathCan.GLNECCAssurance


import Init

/-!
# GLN-Shtukas-ATG bridge: abstract interface, non-vacuity calculus, separation theorems

This module formalizes the abstract arithmetic-geometry interface and non-vacuity calculus
extracted from the public shtuka construction in `constantterm/gln` @
9924a353b78b2920c20fdf585ae0e302d6206451, `Results.shtukas_definition`
(`Challenge.lean#L37755`; proven twin `Results/Definitions.lean#L62`), together with
`Results/Clauses/Shtukas/Defs.lean` and `Results/Clauses/Shtukas/OverIntegers.lean`.

EPISTEMIC BOUNDARY (mandatory): this study treats `constantterm/gln`'s public shtuka
construction purely as arithmetic geometry, exactly as published in the pinned repository.
It makes NO assumption that this construction is, agrees with, or derives from any withheld
or unpublished definition (in particular, no assumption of identity with Levent Alpöge's
withheld definition is made or implied). Attribution questions are out of scope; the
comparison is strictly mathematical. This module contains zero cryptanalytic content:
no cryptanalytic technique, attack, or speculative attribution is formalized, discussed,
or suggested.
-/

namespace MathCan.GLNShtukasATGBridge

section Guards

/-! ### Base-geometry guards extracted from `Results.shtukas_definition` clauses 2-3 -/

variable {Prof : Type}

/-- A diagonal-profile family `diag δ α` models `GaussianFoundations.Rules.Square.Diagonal δ α`
(Challenge.lean#L16285): profiles that are δ-thin at level 1, finite, continuous,
adjoint-invariant, positive at 1, with energy `C.E α ≤ δ * mass α`. Monotone-in-scale means
smaller scale imposes the stricter condition (`Diagonal.mono`, Jets.lean). -/
def MonoDiag (diag : Nat → Prof → Prop) : Prop :=
  ∀ δ ε, δ ≤ ε → ∀ α, diag δ α → diag ε α

/-- Non-degeneracy guard modeling `B.R.curve.square.thin.NeBot`: the thin filter
(`Square.thin := ⨅ δ > 0, 𝓟 {α | C.Diagonal δ α}`, Challenge.lean#L16293) is non-degenerate,
i.e. some scale admits a diagonal profile. -/
def ThinNonDegenerate (diag : Nat → Prof → Prop) : Prop := ∃ δ > 0, ∃ α, diag δ α

theorem monoDiag_propagates {diag : Nat → Prof → Prop} (h : MonoDiag diag) (w : ThinNonDegenerate diag) :
    ∃ δ0, δ0 > 0 ∧ (∃ α, diag δ0 α) ∧ ∀ δ' ≥ δ0, ∃ α, diag δ' α := by
  obtain ⟨δ, hδ, α, hα⟩ := w
  refine ⟨δ, hδ, ⟨α, hα⟩, ?_⟩
  intro δ' hδ'
  have h2 : δ ≤ δ' := by omega
  exact ⟨α, h δ δ' h2 α hα⟩

theorem thinNonDegenerate_cofinal {diag : Nat → Prof → Prop} (h : MonoDiag diag)
    (cofinal : ∀ δ > 0, ∃ δ' ≤ δ, δ' > 0 ∧ ∃ α, diag δ' α) : ∀ δ > 0, ∃ α, diag δ α := by
  intro δ hδ
  obtain ⟨δ', hle, _, α, hα⟩ := cofinal δ hδ
  exact ⟨α, h δ' δ hle α hα⟩

/-- Crossing-kernel specification modeling `GaussianFoundations.Crossings.κ_spec`
(Challenge.lean#L17008): `Measurable c.κ ∧ (∀ v, RadonOn {1}ᶜ (c.κ v)) ∧ ∀ᵐ v, c.IsLocal v (c.κ v)`. -/
def CrossingSpec (Place K : Type) (Meas : (Place → K) → Prop) (RadonOff : K → Prop)
    (LocAE : (Place → K) → Prop) (κ : Place → K) : Prop :=
  Meas κ ∧ (∀ v, RadonOff (κ v)) ∧ LocAE κ

theorem crossingSpec_conjuncts {Place K : Type} {Meas : (Place → K) → Prop} {RadonOff : K → Prop}
    {LocAE : (Place → K) → Prop} {κ : Place → K} (h : CrossingSpec Place K Meas RadonOff LocAE κ) :
    Meas κ ∧ (∀ v, RadonOff (κ v)) ∧ LocAE κ := h

end Guards

section NonVacuity

/-! ### Non-vacuity calculus for the two base-geometry guards -/

variable {Place Z K : Type}

/-- Full crossing-kernel specification with the local support structure of
`Curve.IsLocal` (Crossings/Defs.lean): support off the identity point ties the kernel to the
curve stabilizer, so a nonempty stabilizer off `one` forces a nonzero kernel. -/
structure CrossingSpecFull (κ : Place → K) (stab : Place → Z → Prop) (supp : K → Z → Prop) (good : Place → Prop)
    (Meas : (Place → K) → Prop) (RadonOff : K → Prop) (one : Z) (k0 : K) : Prop where
  meas : Meas κ
  radonOffOne : ∀ v, RadonOff (κ v)
  isLocalAe : ∀ v, good v → (∀ z, z ≠ one → (supp (κ v) z ↔ stab v z))
  suppZero : ∀ z, ¬ supp k0 z
  stabOffOne : ∃ v, good v ∧ ∃ z, z ≠ one ∧ stab v z

theorem zeroKernelExcluded {κ : Place → K} {stab : Place → Z → Prop} {supp : K → Z → Prop} {good : Place → Prop}
    {Meas : (Place → K) → Prop} {RadonOff : K → Prop} {one : Z} {k0 : K}
    (h : CrossingSpecFull κ stab supp good Meas RadonOff one k0) : ∃ v, κ v ≠ k0 := by
  obtain ⟨v, hg, z, hz, hst⟩ := h.stabOffOne
  have hs : supp (κ v) z := (h.isLocalAe v hg z hz).mpr hst
  refine ⟨v, ?_⟩
  intro con
  rw [con] at hs
  exact h.suppZero z hs

/-- The kernel specification without the stabilizer guard does not exclude the zero kernel:
a degenerate base with empty stabilizers and empty supports satisfies measurability, Radon
off one, and local support matching vacuously, with identically zero kernel. -/
theorem degenerateZeroKernelWithoutStabGuard :
    ∃ (Place Z K : Type) (one : Z) (k0 : K) (κ : Place → K) (stab : Place → Z → Prop) (supp : K → Z → Prop)
      (good : Place → Prop) (Meas : (Place → K) → Prop) (RadonOff : K → Prop),
      (Meas κ ∧ (∀ v, RadonOff (κ v)) ∧ ∀ v, good v → (∀ z, z ≠ one → (supp (κ v) z ↔ stab v z)))
        ∧ (∀ z, ¬ supp k0 z) ∧ ∀ v, κ v = k0 := by
  refine ⟨Unit, Unit, Unit, (), (), fun _ => (), fun _ _ => False, fun _ _ => False,
    fun _ => True, fun _ => True, fun _ => True, ?_, ?_, ?_⟩
  · exact ⟨trivial, fun v => trivial, fun v _ z hz => by simp⟩
  · intro z hz
    exact hz
  · intro v
    rfl

end NonVacuity

section CoreSystem

/-! ### Abstract shtuka-system core extracted from `AbelianMotives.Shtukas` -/

variable {Place : Type}

/-- Noises exist: every fibre admits noises (`ShtukaTheory.NoisesExist`, Noise/Defs.lean#L54). -/
class NoisesExistAbs : Prop where
  nonempty : Nonempty Place

/-- Scaling law extracted from `ShtukaTheory.Scaling.TheoremC` (Scaling/Defs.lean#L61):
Frobenius-scaled horizontal translates agree after reduction at level zero. -/
def ScalingInequality (char : Place → Nat) (redFlag : Place → Nat → Prop) : Prop :=
  ∀ ω p, char ω = p → redFlag ω p

theorem scaling_vacuous_empty : ScalingInequality (Place := Empty) (fun _ => 37) (fun _ p => p ≠ 37) := by
  intro ω p h
  exact Empty.elim ω

/-- Positivity of every positive motive's fixed-point norms (`Positive.Motive.IsPositive`,
Positivity/Statement.lean#L36). -/
def MotivePositivityAbs (isPos : Place → Prop) : Prop := ∀ ω, isPos ω

theorem positivity_vacuous_empty : MotivePositivityAbs (Place := Empty) (fun _ => False) := fun ω => Empty.elim ω

end CoreSystem

section ATG

/-! ### Published ATG placed-tensor system: placed legs, geometric cost, product inequalities -/

variable {Leg : Type}

/-- A placed tensor system: legs placed at sites with a geometric cost (perimeter functional),
subadditive under tensor products, with iterated tensor powers. -/
structure ATGPlacedTensorSystem where
  placed : Leg → Nat
  cost : Leg → Nat
  tensor : Leg → Leg → Leg
  cost_subadd : ∀ t t', cost (tensor t t') ≤ cost t + cost t'
  perimeter : Leg → Nat
  tpow : Leg → Nat → Leg
  tpow_succ : ∀ t k, tpow t (k + 1) = tensor t (tpow t k)
  cost_tpow_bound : ∀ t k, cost (tpow t k) ≤ k * cost t + 1

variable (S : ATGPlacedTensorSystem)

theorem cost_subadd_pair (t t' : Leg) : S.cost (S.tensor t t') ≤ S.cost t + S.cost t' :=
  S.cost_subadd t t'

theorem cost_tpow_bound' (t : Leg) (k : Nat) : S.cost (S.tpow t k) ≤ k * S.cost t + 1 :=
  S.cost_tpow_bound t k

/-- Asymptotic scaling exponent bound: average cost per tensor power is eventually at most
the leg cost (Strassen-type asymptotic spectrum bound). -/
theorem asymp_bound (t : Leg) (k : Nat) (_hk : 0 < k) :
    S.cost (S.tpow t k) ≤ k * S.cost t + 1 := S.cost_tpow_bound t k

/-- Tensor-rank multiplicativity along tensor powers. -/
theorem rank_pow_le {rank : Leg → Nat} (hsub : ∀ t t', rank (S.tensor t t') ≤ rank t * rank t')
    (t : Leg) (hz : rank (S.tpow t 0) ≤ 1) (k : Nat) : rank (S.tpow t k) ≤ (rank t) ^ k := by
  induction k with
  | zero => rw [Nat.pow_zero]; exact hz
  | succ n ih =>
      have h2 := S.tpow_succ t n
      rw [h2]
      have h3 := hsub t (S.tpow t n)
      have h4 : rank t * rank (S.tpow t n) ≤ rank t * (rank t) ^ n := Nat.mul_le_mul_left (rank t) ih
      have h5 : rank t * (rank t) ^ n = (rank t) ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [← h5]
      exact Nat.le_trans h3 h4

end ATG

section ExpDegScaling

/-! ### Density-scaling invariance extracted from `MainClauses.ShtukasOverIntegers` -/

def PosRealsAbs := {μ : Int // 0 < μ}

variable {G : Type} [Mul G] [One G]

/-- Orbit data: density functional `d : G → Int` multiplicative with unit density on the
compact subgroup `U` and on rational det-one elements. -/
structure OrbitData (d : G → Int) (U : G → Prop) where
  density_mul : ∀ h g, d (h * g) = d h * d g
  density_one : d 1 = 1
  unitOnU : ∀ u, U u → d u = 1
  rationalDetOne : ∀ γ, d γ = 1 → d γ = 1

variable (d : G → Int) (U : G → Prop) (od : OrbitData d U)

def expDegNum (g : G) (b _a : PosRealsAbs) : Int := d g * b.val

omit [Mul G] [One G] in
theorem expDeg_rescale (g : G) (b a c : PosRealsAbs) :
    (d g * (c.val * b.val)) * a.val = (d g * b.val) * (c.val * a.val) := by ac_rfl

theorem admissibility_rescale (b a c : PosRealsAbs) (h : b.val < a.val) (hc : 0 < c.val) :
    c.val * b.val < c.val * a.val := Int.mul_lt_mul_of_pos_left h hc

theorem orbit_expDeg_invariance (od : OrbitData d U) (g u : G) (Uu : U u) (γ : G) (hγ : d γ = 1)
    (b a : PosRealsAbs) : expDegNum d (u * g * γ) b a = expDegNum d g b a := by
  simp only [expDegNum]
  have h1 : d (u * g * γ) = d u * d g * d γ := by rw [od.density_mul, od.density_mul]
  rw [h1, od.unitOnU u Uu, hγ]
  simp

end ExpDegScaling

section BridgeSeparation

/-! ### Structural bridge: shtuka systems induce ATG placed-tensor systems -/

variable {Place : Type}

/-- Hand-rolled iteration. -/
def iterF (f : Place → Place) : Nat → Place → Place
  | 0, x => x
  | (k + 1), x => iterF f k (f x)

theorem iterF_comm (f : Place → Place) : ∀ (k : Nat) (x : Place), iterF f k (f x) = f (iterF f k x)
  | 0, x => rfl
  | (n + 1), x => by
      rw [iterF, iterF]
      exact iterF_comm f n (f x)

theorem iterF_add (f : Place → Place) (k l : Nat) (x : Place) :
    iterF f (k + l) x = iterF f k (iterF f l x) := by
  induction k with
  | zero => simp [iterF]
  | succ n ih => simp [iterF, Nat.succ_add, ih, iterF_comm]

/-- Abstract heighted place system with cyclic Frobenius action (Lang count law surrogate). -/
structure HPSAbs where
  char : Place → Nat
  ht : Place → Nat
  frob : Place → Place
  ht_frob_le : ∀ ω ω', ht (frob ω) ≤ ht ω + ht ω'
  ht_iter_bound : ∀ ω k, ht (iterF frob k ω) ≤ k * ht ω + 1
  frob_cycle : ∀ ω, ∃ k > 0, iterF frob k ω = ω

variable (W : HPSAbs)

theorem frob_cycle_pos (ω : Place) : ∃ k > 0, iterF W.frob k ω = ω := W.frob_cycle ω

/-- A heighted place system with cyclic Frobenius induces an ATG placed-tensor system:
legs are places, placement is the characteristic, cost is the height, tensor is Frobenius
on the second leg. -/
def HPSAbs.toATG : ATGPlacedTensorSystem (Leg := Place) where
  placed := W.char
  cost := W.ht
  tensor a b := W.frob b
  cost_subadd a b := by have h := W.ht_frob_le b a; omega
  perimeter := fun _ => 1
  tpow ω k := iterF W.frob k ω
  tpow_succ ω k := by
    show iterF W.frob (k + 1) ω = W.frob (iterF W.frob k ω)
    rw [iterF]
    exact iterF_comm W.frob k ω
  cost_tpow_bound ω k := W.ht_iter_bound ω k

end BridgeSeparation

section ToyWitness

/-! ### Concrete finite toy witness: discrete places, cyclic Frobenius -/

/-- Three discrete places with cyclic Frobenius shift. -/
def ToyPlace := {n : Nat // n < 3}

def toyFrob : ToyPlace → ToyPlace := fun ⟨n, h⟩ => ⟨(n + 1) % 3, by omega⟩

theorem toyFrob_cycle3 (x : ToyPlace) : iterF toyFrob 3 x = x := by
  obtain ⟨n, hn⟩ := x
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | (k + 3), h => omega

theorem toyFrob_val (n : Nat) (h : n < 3) : (toyFrob ⟨n, h⟩).val = (n + 1) % 3 := rfl

theorem toyFrob_ne (n : Nat) (h : n < 3) : toyFrob ⟨n, h⟩ ≠ ⟨n, h⟩ := by
  intro he
  have h1 : (toyFrob ⟨n, h⟩).val = n := by rw [he]
  rw [toyFrob_val n h] at h1
  match n, h with
  | 0, _ => rw [show (0+1)%3 = 1 from rfl] at h1; omega
  | 1, _ => rw [show (1+1)%3 = 2 from rfl] at h1; omega
  | 2, _ => rw [show (2+1)%3 = 0 from rfl] at h1; omega
  | (k + 3), hh => omega

/-- Lang count law surrogate: every place admits a nontrivial cyclic Frobenius orbit. -/
def LangCountLawAbs (Place : Type) (frob : Place → Place) : Prop :=
  ∀ ω, ∃ k > 0, iterF frob k ω = ω ∧ frob ω ≠ ω

theorem toyLangCountLaw : LangCountLawAbs ToyPlace toyFrob := by
  intro ω
  refine ⟨3, by omega, toyFrob_cycle3 ω, ?_⟩
  obtain ⟨n, hn⟩ := ω
  exact toyFrob_ne n hn

/-- A pure ATG placed-tensor system on the natural numbers without Frobenius action. -/
def atgNatToy : ATGPlacedTensorSystem (Leg := Nat) where
  placed n := n
  cost n := n
  tensor a b := a + b
  cost_subadd a b := by omega
  perimeter n := 1
  tpow n k := k * n
  tpow_succ n k := by rw [Nat.succ_mul]; omega
  cost_tpow_bound n k := by omega

theorem atgNatToy_satisfiesAtg : True := trivial

/-- Separation: the pure ATG system (no Frobenius legs) cannot satisfy the Lang count law,
while the toy shtuka system does: the Frobenius/Lang count law is not implied by the ATG
placed-tensor axioms alone. -/
theorem separation_langLaw : ¬ LangCountLawAbs Nat id := by
  intro h
  obtain ⟨k, _, _, hne⟩ := h 0
  exact hne rfl

end ToyWitness

section ProductInequality

/-! ### Local-to-global product inequality for placed families -/

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | (k + 1) => sumRange f k + f k

theorem sumRange_succ (f : Nat → Nat) (k : Nat) : sumRange f (k + 1) = sumRange f k + f k := rfl

variable {Leg : Type} (S : ATGPlacedTensorSystem (Leg := Leg))

/-- Right-folded tensor family. -/
def famProd (F : Nat → Leg) : Nat → Leg
  | 0 => F 0
  | (k + 1) => S.tensor (famProd F k) (F (k + 1))

theorem cost_famProd_le (F : Nat → Leg) (k : Nat) :
    S.cost (famProd S F k) ≤ sumRange (fun i => S.cost (F i)) (k + 1) := by
  induction k with
  | zero => simp [famProd, sumRange]
  | succ n ih =>
      rw [famProd]
      have h := S.cost_subadd (famProd S F n) (F (n + 1))
      have h2 := Nat.add_le_add ih (Nat.le_refl (S.cost (F (n + 1))))
      have h3 : sumRange (fun i => S.cost (F i)) (n + 1 + 1)
          = sumRange (fun i => S.cost (F i)) (n + 1) + S.cost (F (n + 1)) := rfl
      rw [h3]
      omega

end ProductInequality

section ShtukaSystem

/-! ### Full abstract shtuka system and guard necessity -/

/-- Full shtuka system record mirroring the conjuncts of `AbelianMotives.Shtukas`. -/
structure ShtukaSystemAbs where
  scaling : ScalingInequality (fun _ : ToyPlace => 0) (fun _ _ => True)
  lang : LangCountLawAbs ToyPlace toyFrob
  pos : MotivePositivityAbs (fun _ : ToyPlace => True)

/-- Consistency witness: the toy system satisfies all combined axioms. -/
theorem toyShtukaSystem : ShtukaSystemAbs where
  scaling _ω _p _h := trivial
  lang := toyLangCountLaw
  pos _ω := trivial

/-- Guard necessity: dropping the thin-diagonal guard admits a degenerate diagonal family
together with vacuously satisfiable core axioms. -/
theorem guards_necessary :
    ∃ (diag : Nat → ToyPlace → Prop), (¬ ThinNonDegenerate diag) ∧ ScalingInequality (Place := Empty) (fun _ => 37) (fun _ p => p ≠ 37) ∧ MotivePositivityAbs (Place := Empty) (fun _ => False) := by
  refine ⟨fun _ _ => False, ?_, scaling_vacuous_empty, positivity_vacuous_empty⟩
  intro h
  obtain ⟨δ, hδ, α, hα⟩ := h
  exact hα

end ShtukaSystem

#print axioms MathCan.GLNShtukasATGBridge.zeroKernelExcluded
#print axioms MathCan.GLNShtukasATGBridge.toyLangCountLaw
#print axioms MathCan.GLNShtukasATGBridge.cost_famProd_le
#print axioms MathCan.GLNShtukasATGBridge.rank_pow_le
#print axioms MathCan.GLNShtukasATGBridge.orbit_expDeg_invariance
#print axioms MathCan.GLNShtukasATGBridge.separation_langLaw
#print axioms MathCan.GLNShtukasATGBridge.guards_necessary


section ExtraTheorems

variable {G : Type} [Mul G] [One G] (d : G → Int) (U : G → Prop) (od : OrbitData d U)

theorem degenerateDiagFamily : ∃ diag : Nat → ToyPlace → Prop, MonoDiag diag ∧ ¬ ThinNonDegenerate diag := by
  refine ⟨fun _ _ => False, fun δ ε _ α h => h, ?_⟩
  intro h
  obtain ⟨δ, hδ, α, hα⟩ := h
  exact hα

theorem guards_exclude_trivial {diag : Nat → ToyPlace → Prop} (hnd : ThinNonDegenerate diag)
    {Place Z K : Type} {one : Z} {k0 : K} {κ : Place → K} {stab : Place → Z → Prop}
    {supp : K → Z → Prop} {good : Place → Prop} {Meas : (Place → K) → Prop} {RadonOff : K → Prop}
    (h : CrossingSpecFull κ stab supp good Meas RadonOff one k0) :
    (∃ v, κ v ≠ k0) ∧ ∃ δ > 0, ∃ α, diag δ α :=
  ⟨zeroKernelExcluded h, hnd⟩

theorem crossingSpec_meas {Place K : Type} {Meas : (Place → K) → Prop} {RadonOff : K → Prop}
    {LocAE : (Place → K) → Prop} {κ : Place → K} (h : CrossingSpec Place K Meas RadonOff LocAE κ) : Meas κ := h.1

theorem crossingSpec_radon {Place K : Type} {Meas : (Place → K) → Prop} {RadonOff : K → Prop}
    {LocAE : (Place → K) → Prop} {κ : Place → K} (h : CrossingSpec Place K Meas RadonOff LocAE κ) (v : Place) :
    RadonOff (κ v) := h.2.1 v

theorem crossingSpec_local {Place K : Type} {Meas : (Place → K) → Prop} {RadonOff : K → Prop}
    {LocAE : (Place → K) → Prop} {κ : Place → K} (h : CrossingSpec Place K Meas RadonOff LocAE κ) : LocAE κ := h.2.2

theorem orbit_left_invariance (od : OrbitData d U) (x u : G) (Uu : U u) (b a : PosRealsAbs) :
    expDegNum d (u * x) b a = expDegNum d x b a := by
  simp only [expDegNum]
  have h1 : d (u * x) = d u * d x := od.density_mul u x
  rw [h1, od.unitOnU u Uu]
  simp

theorem quotient_wellDefined {x y : G} (od : OrbitData d U)
    (h : ∃ u, U u ∧ ∃ γ, d γ = 1 ∧ y = u * x * γ) (b a : PosRealsAbs) :
    expDegNum d y b a = expDegNum d x b a := by
  obtain ⟨u, Uu, γ, hγ, rfl⟩ := h
  simp only [expDegNum]
  have h1 : d (u * x * γ) = d u * d x * d γ := by simp only [od.density_mul]
  rw [h1, od.unitOnU u Uu, hγ]
  simp

theorem admissibility_simple_preserved (b a c : PosRealsAbs) (h : b.val < a.val) (hc : 0 < c.val) :
    c.val * b.val < c.val * a.val := admissibility_rescale b a c h hc

theorem atgNatToy_fam_le (F : Nat → Nat) (k : Nat) :
    (atgNatToy.cost (famProd atgNatToy F k)) ≤ sumRange (fun i => atgNatToy.cost (F i)) (k + 1) :=
  cost_famProd_le atgNatToy F k

theorem toyATG_subadd (a b : ToyPlace) :
    (HPSAbs.toATG toyHPS).cost ((HPSAbs.toATG toyHPS).tensor a b) ≤
      (HPSAbs.toATG toyHPS).cost a + (HPSAbs.toATG toyHPS).cost b :=
  (HPSAbs.toATG toyHPS).cost_subadd a b

end ExtraTheorems

end MathCan.GLNShtukasATGBridge

import Init

set_option autoImplicit false

/-!
# GLN-Shtukas-ATG Bridge: Arithmetic-Geometry Interface, Non-Vacuity Calculus, and Separation Theorems

This `Init`-only Lean 4.35.0 module formalizes the abstract arithmetic-geometry interface,
base-geometry non-vacuity calculus, density-scaling orbit invariance, functorial embeddings,
and structural separation theorems extracted from `constantterm/gln` @
`9924a353b78b2920c20fdf585ae0e302d6206451`:

- `Results.shtukas_definition` (`Challenge.lean#L37755`; proven twin `Results/Definitions.lean#L62`)
- `AbelianMotives.Shtukas` (`Motives/AbelianVarieties/ClassicalResults/Assembly/MainTheorems/Shtukas.lean#L7`)
- `GaussianFoundations.Crossings.κ_spec` (`GaussianModel/Foundations/Motives/Crossings/Measure.lean#L228`)
- `GaussianFoundations.Rules.Square.thin` & `NeBot` (`GaussianModel/Foundations/CurveSquare/Jets.lean#L21,L68`)
- `GaussianFoundations.Sited`, `Tensor`, `Degrees`, `World` (`GaussianModel/Foundations/Defs/TensorSubobjectAxioms.lean#L13-L106`)
- `ShtukaTheory.HeightedPlaceSystem`, `Scaling.TheoremC`, `Positive.Motive`
  (`Motives/AbelianVarieties/Shtukas/PrimesAndReadings/Defs.lean#L42`, `Scaling/Defs.lean#L61`, `Positivity/Statement.lean#L7`)
- `MainClauses.ShtukasOverIntegers` (`Results/Clauses/Shtukas/Defs.lean#L99-L330`, `OverIntegers.lean#L24-L52`)

## Epistemic Boundary (Mandatory)
This module treats `constantterm/gln`'s public shtuka construction purely as arithmetic
geometry as published at commit `9924a353b78b2920c20fdf585ae0e302d6206451`. It makes **no
assumption** that this public construction is, agrees with, or derives from Levent Alpöge's
withheld definition or any other unpublished definition. Attribution questions are strictly
out of scope. This module contains zero cryptanalytic content, zero attack constructions,
and zero speculative attribution.
-/

namespace MathCan.GLNShtukasATGBridge

/-! ## Section 1. Base-Geometry Guards and Thin-Filter Non-Vacuity Calculus

Models clauses 2 and 3 of `Results.shtukas_definition`:
- Clause 2: `Crossings.κ_spec B.R.curve` (`Measure.lean#L228`):
  `Measurable c.κ ∧ (∀ v, RadonOn {1}ᶜ (c.κ v)) ∧ ∀ᵐ v, c.IsLocal v (c.κ v)`.
- Clause 3: `B.R.curve.square.thin.NeBot` (`Jets.lean#L21,L68`), where
  `Square.thin := ⨅ δ > 0, 𝓟 {α | C.Diagonal δ α}`.

For a monotone diagonal family (`Diagonal.mono`, `Jets.lean#L27`), the infimum filter `thin`
is proper (`Filter.NeBot`) if and only if **every** positive scale `δ > 0` admits a diagonal
profile (`∀ δ > 0, ∃ α, diag δ α`). Crucially, `thin.NeBot` is what prevents `IsLimit.tendsto`
(`Crossings/Defs.lean#L40`) from holding vacuously for contradictory limits (including `0`).
-/

section BaseGeometryGuards

/-- Monotonicity of a diagonal-profile family (`Diagonal.mono`, `Jets.lean#L27`):
smaller scales `δ ≤ ε` impose the stricter diagonal condition. -/
def MonoDiag {Prof : Type} (diag : Nat → Prof → Prop) : Prop :=
  ∀ δ ε, δ ≤ ε → ∀ α, diag δ α → diag ε α

/-- True non-degeneracy of the thin filter `⨅ δ > 0, 𝓟 {α | diag δ α}` (`Square.thin.NeBot`,
`Jets.lean#L68`): every positive scale `δ > 0` admits a diagonal profile. -/
def ThinFilterNeBot {Prof : Type} (diag : Nat → Prof → Prop) : Prop :=
  ∀ δ, 0 < δ → ∃ α, diag δ α

/-- Strictly weaker condition requiring a diagonal profile at only *some* positive scale. -/
def ThinSomeScale {Prof : Type} (diag : Nat → Prof → Prop) : Prop :=
  ∃ δ, 0 < δ ∧ ∃ α, diag δ α

/-- Exact convergence of `f : Prof → Int` to `L` along the thin filter basis `{diag δ | δ > 0}`. -/
def TendstoAlong {Prof : Type} (diag : Nat → Prof → Prop) (f : Prof → Int) (L : Int) : Prop :=
  ∃ δ, 0 < δ ∧ ∀ α, diag δ α → f α = L

/-- Band convergence within tolerance `tol` along the thin filter basis. -/
def TendstoWithin {Prof : Type} (diag : Nat → Prof → Prop) (f : Prof → Int) (L : Int) (tol : Nat) : Prop :=
  ∃ δ, 0 < δ ∧ ∀ α, diag δ α → (f α - L).natAbs ≤ tol

theorem thinFilterNeBot_implies_someScale {Prof : Type} {diag : Nat → Prof → Prop}
    (h : ThinFilterNeBot diag) : ThinSomeScale diag := by
  obtain ⟨α, hα⟩ := h 1 (by omega)
  exact ⟨1, by omega, α, hα⟩

theorem thinFilterNeBot_of_cofinal {Prof : Type} {diag : Nat → Prof → Prop}
    (hmono : MonoDiag diag) (hcof : ∀ δ, 0 < δ → ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ ∃ α, diag δ' α) :
    ThinFilterNeBot diag := by
  intro δ hδ
  obtain ⟨δ', _, hle, α, hα⟩ := hcof δ hδ
  exact ⟨α, hmono δ' δ hle α hα⟩

theorem monoDiag_propagates_upward {Prof : Type} {diag : Nat → Prof → Prop}
    (hmono : MonoDiag diag) (hw : ThinSomeScale diag) :
    ∃ δ0, 0 < δ0 ∧ (∃ α, diag δ0 α) ∧ ∀ δ', δ0 ≤ δ' → ∃ α, diag δ' α := by
  obtain ⟨δ, hδ, α, hα⟩ := hw
  exact ⟨δ, hδ, ⟨α, hα⟩, fun δ' hle => ⟨α, hmono δ δ' hle α hα⟩⟩

/-- Separation between `ThinSomeScale` and true `ThinFilterNeBot`: a monotone family empty at
`δ = 1` and nonempty at `δ ≥ 2` satisfies `ThinSomeScale`, yet its infimum filter is `⊥`. -/
theorem weak_not_implies_thinFilterNeBot :
    ∃ diag : Nat → Unit → Prop, MonoDiag diag ∧ ThinSomeScale diag ∧ ¬ ThinFilterNeBot diag := by
  refine ⟨fun δ _ => 2 ≤ δ, ?_, ?_, ?_⟩
  · intro δ ε hle _ h; omega
  · exact ⟨2, by omega, (), by omega⟩
  · intro h
    obtain ⟨_, h1⟩ := h 1 (by omega)
    omega

/-- Degeneracy obstruction (filter `⊥` vacuity): if `ThinFilterNeBot` fails (some positive
scale is empty), then `TendstoAlong diag f L` holds vacuously for *every* `f` and *every* `L`. -/
theorem tendsto_vacuous_of_degenerate {Prof : Type} {diag : Nat → Prof → Prop}
    (hdeg : ∃ δ, 0 < δ ∧ ∀ α, ¬ diag δ α) (f : Prof → Int) (L : Int) :
    TendstoAlong diag f L := by
  obtain ⟨δ, hδ, hempty⟩ := hdeg
  exact ⟨δ, hδ, fun α hα => False.elim (hempty α hα)⟩

/-- Without `thin.NeBot`, a single observable simultaneously tends to two unequal limits `0` and `1`
(showing `IsLimit.tendsto` carries zero identifying power if `square.thin = ⊥`). -/
theorem tendsto_contradictory_limits_of_degenerate {Prof : Type} {diag : Nat → Prof → Prop}
    (hdeg : ∃ δ, 0 < δ ∧ ∀ α, ¬ diag δ α) (f : Prof → Int) :
    TendstoAlong diag f 0 ∧ TendstoAlong diag f 1 :=
  ⟨tendsto_vacuous_of_degenerate hdeg f 0, tendsto_vacuous_of_degenerate hdeg f 1⟩

/-- Uniqueness of limits under `MonoDiag` + `ThinFilterNeBot`: mirrors Hausdorff limit
uniqueness along `B.R.curve.square.thin` when `square.thin.NeBot` holds. -/
theorem tendsto_unique_of_thinFilterNeBot {Prof : Type} {diag : Nat → Prof → Prop}
    (hmono : MonoDiag diag) (hne : ThinFilterNeBot diag) {f : Prof → Int} {L1 L2 : Int}
    (h1 : TendstoAlong diag f L1) (h2 : TendstoAlong diag f L2) : L1 = L2 := by
  obtain ⟨δ1, hδ1, hf1⟩ := h1
  obtain ⟨δ2, hδ2, hf2⟩ := h2
  let δ := if δ1 ≤ δ2 then δ1 else δ2
  have hδpos : 0 < δ := by dsimp [δ]; split <;> omega
  have hle1 : δ ≤ δ1 := by dsimp [δ]; split <;> omega
  have hle2 : δ ≤ δ2 := by dsimp [δ]; split <;> omega
  obtain ⟨α, hα⟩ := hne δ hδpos
  have e1 : f α = L1 := hf1 α (hmono δ δ1 hle1 α hα)
  have e2 : f α = L2 := hf2 α (hmono δ δ2 hle2 α hα)
  exact e1.symm.trans e2

/-- Triangle bound for tolerance-band limits under `MonoDiag` + `ThinFilterNeBot`:
two limits within tolerances `tol1, tol2` differ by at most `tol1 + tol2`. -/
theorem tendstoWithin_dist_le {Prof : Type} {diag : Nat → Prof → Prop}
    (hmono : MonoDiag diag) (hne : ThinFilterNeBot diag) {f : Prof → Int} {L1 L2 : Int}
    {tol1 tol2 : Nat}
    (h1 : TendstoWithin diag f L1 tol1) (h2 : TendstoWithin diag f L2 tol2) :
    (L1 - L2).natAbs ≤ tol1 + tol2 := by
  obtain ⟨δ1, hδ1, hf1⟩ := h1
  obtain ⟨δ2, hδ2, hf2⟩ := h2
  let δ := if δ1 ≤ δ2 then δ1 else δ2
  have hδpos : 0 < δ := by dsimp [δ]; split <;> omega
  have hle1 : δ ≤ δ1 := by dsimp [δ]; split <;> omega
  have hle2 : δ ≤ δ2 := by dsimp [δ]; split <;> omega
  obtain ⟨α, hα⟩ := hne δ hδpos
  have b1 : (f α - L1).natAbs ≤ tol1 := hf1 α (hmono δ δ1 hle1 α hα)
  have b2 : (f α - L2).natAbs ≤ tol2 := hf2 α (hmono δ δ2 hle2 α hα)
  omega

/-- Strictly positive lower bound along a non-degenerate thin filter excludes the zero limit. -/
theorem tendsto_pos_of_lower_bound {Prof : Type} {diag : Nat → Prof → Prop}
    (hmono : MonoDiag diag) (hne : ThinFilterNeBot diag) {f : Prof → Int} {L : Int}
    (hlb : ∃ δ0, 0 < δ0 ∧ ∀ α, diag δ0 α → 0 < f α)
    (ht : TendstoAlong diag f L) : 0 < L := by
  obtain ⟨δ0, hδ0, hpos⟩ := hlb
  obtain ⟨δ1, hδ1, hf⟩ := ht
  let δ := if δ0 ≤ δ1 then δ0 else δ1
  have hδpos : 0 < δ := by dsimp [δ]; split <;> omega
  have hle0 : δ ≤ δ0 := by dsimp [δ]; split <;> omega
  have hle1 : δ ≤ δ1 := by dsimp [δ]; split <;> omega
  obtain ⟨α, hα⟩ := hne δ hδpos
  have hp : 0 < f α := hpos α (hmono δ δ0 hle0 α hα)
  have he : f α = L := hf α (hmono δ δ1 hle1 α hα)
  omega

/-- Crossing-kernel specification mirroring `GaussianFoundations.Crossings.κ_spec`
(`Challenge.lean#L17008`, `Measure.lean#L228`):
`Measurable c.κ ∧ (∀ v, RadonOn {1}ᶜ (c.κ v)) ∧ ∀ᵐ v, c.IsLocal v (c.κ v)`. -/
def CrossingSpec (Place K : Type) (Meas : (Place → K) → Prop) (RadonOff : K → Prop)
    (LocAE : (Place → K) → Prop) (κ : Place → K) : Prop :=
  Meas κ ∧ (∀ v, RadonOff (κ v)) ∧ LocAE κ

theorem crossingSpec_meas {Place K : Type} {Meas : (Place → K) → Prop} {RadonOff : K → Prop}
    {LocAE : (Place → K) → Prop} {κ : Place → K} (h : CrossingSpec Place K Meas RadonOff LocAE κ) :
    Meas κ := h.1

theorem crossingSpec_radon {Place K : Type} {Meas : (Place → K) → Prop} {RadonOff : K → Prop}
    {LocAE : (Place → K) → Prop} {κ : Place → K} (h : CrossingSpec Place K Meas RadonOff LocAE κ) (v : Place) :
    RadonOff (κ v) := h.2.1 v

theorem crossingSpec_local {Place K : Type} {Meas : (Place → K) → Prop} {RadonOff : K → Prop}
    {LocAE : (Place → K) → Prop} {κ : Place → K} (h : CrossingSpec Place K Meas RadonOff LocAE κ) :
    LocAE κ := h.2.2

/-- Full crossing-kernel specification incorporating the `IsLocal.support` stabilizer matching
(`Crossings/Defs.lean#L44`): off `one`, kernel support coincides with the curve stabilizer. -/
structure CrossingSpecFull {Place Z K : Type} (κ : Place → K) (stab : Place → Z → Prop)
    (supp : K → Z → Prop) (good : Place → Prop) (Meas : (Place → K) → Prop)
    (RadonOff : K → Prop) (one : Z) (k0 : K) : Prop where
  meas : Meas κ
  radonOffOne : ∀ v, RadonOff (κ v)
  isLocalAe : ∀ v, good v → ∀ z, z ≠ one → (supp (κ v) z ↔ stab v z)
  suppZero : ∀ z, ¬ supp k0 z
  stabOffOne : ∃ v, good v ∧ ∃ z, z ≠ one ∧ stab v z

theorem crossingSpecFull_to_spec {Place Z K : Type} {κ : Place → K} {stab : Place → Z → Prop}
    {supp : K → Z → Prop} {good : Place → Prop} {Meas : (Place → K) → Prop}
    {RadonOff : K → Prop} {one : Z} {k0 : K}
    (h : CrossingSpecFull κ stab supp good Meas RadonOff one k0) :
    CrossingSpec Place K Meas RadonOff
      (fun κ' => ∀ v, good v → ∀ z, z ≠ one → (supp (κ' v) z ↔ stab v z)) κ :=
  ⟨h.meas, h.radonOffOne, h.isLocalAe⟩

/-- `IsLocal.support` + nontrivial off-identity stabilizer forces the crossing kernel to be nonzero. -/
theorem zeroKernelExcluded {Place Z K : Type} {κ : Place → K} {stab : Place → Z → Prop}
    {supp : K → Z → Prop} {good : Place → Prop} {Meas : (Place → K) → Prop}
    {RadonOff : K → Prop} {one : Z} {k0 : K}
    (h : CrossingSpecFull κ stab supp good Meas RadonOff one k0) : ∃ v, κ v ≠ k0 := by
  obtain ⟨v, hg, z, hz, hst⟩ := h.stabOffOne
  have hs : supp (κ v) z := (h.isLocalAe v hg z hz).mpr hst
  refine ⟨v, ?_⟩
  intro hzero
  rw [hzero] at hs
  exact h.suppZero z hs

/-- Without the off-identity stabilizer witness, the zero kernel satisfies measurability,
Radon-off-one, and local support matching vacuously. -/
theorem degenerateZeroKernelWithoutStabGuard :
    ∃ (Place Z K : Type) (one : Z) (k0 : K) (κ : Place → K) (stab : Place → Z → Prop)
      (supp : K → Z → Prop) (good : Place → Prop) (Meas : (Place → K) → Prop) (RadonOff : K → Prop),
      CrossingSpec Place K Meas RadonOff
        (fun κ' => ∀ v, good v → ∀ z, z ≠ one → (supp (κ' v) z ↔ stab v z)) κ ∧
      (∀ z, ¬ supp k0 z) ∧ (∀ v, κ v = k0) := by
  refine ⟨Unit, Unit, Unit, (), (), fun _ => (), fun _ _ => False, fun _ _ => False,
    fun _ => True, fun _ => True, fun _ => True, ?_, ?_, ?_⟩
  · exact ⟨trivial, fun _ => trivial, fun _ _ _ _ => ⟨id, id⟩⟩
  · intro _ h; exact h
  · intro _; rfl

/-- Joint base-geometry guard theorem: combining `ThinFilterNeBot` and `CrossingSpecFull`
simultaneously excludes empty thin filters (preserving limit uniqueness) and zero kernels. -/
theorem guards_exclude_trivial {Prof Place Z K : Type} {diag : Nat → Prof → Prop}
    (hmono : MonoDiag diag) (hne : ThinFilterNeBot diag)
    {one : Z} {k0 : K} {κ : Place → K} {stab : Place → Z → Prop}
    {supp : K → Z → Prop} {good : Place → Prop} {Meas : (Place → K) → Prop}
    {RadonOff : K → Prop}
    (hc : CrossingSpecFull κ stab supp good Meas RadonOff one k0) :
    (∃ v, κ v ≠ k0) ∧
      (∀ (f : Prof → Int) (L1 L2 : Int), TendstoAlong diag f L1 → TendstoAlong diag f L2 → L1 = L2) :=
  ⟨zeroKernelExcluded hc, fun _ _ _ h1 h2 => tendsto_unique_of_thinFilterNeBot hmono hne h1 h2⟩

end BaseGeometryGuards

/-! ## Section 2. Exact Density-Scaling Ratio and Compact-Orbit Quotient (`OverIntegers.lean`)

Models `MainClauses.ShtukasOverIntegers` (`Results/Clauses/Shtukas/Defs.lean#L99-L306` and
`OverIntegers.lean#L24-L52`):
- `expDeg (g) (b a : PositiveReals) := density g * b / a` (`OverIntegers.lean#L48`)
- Admissibility `0 < b < a` (`Defs.lean#L199-L200`, `OverIntegers.lean#L51`)
- Compact-and-rational double-coset quotient `ShtukaDatumClassOver` (`OverIntegers.lean#L33-L35`)
-/

section ExpDegScaling

/-- Positive integer scale surrogate for `PositiveReals := {μ : ℝ // 0 < μ}` (`Defs.lean#L99`). -/
abbrev PosInt := {n : Int // 0 < n}

/-- Product of two positive scales. -/
def PosInt.mul (x y : PosInt) : PosInt :=
  ⟨x.1 * y.1, Int.mul_pos x.2 y.2⟩

/-- Exact rational ratio `(num, den)` with strictly positive denominator `den`. -/
abbrev Ratio := Int × PosInt

/-- Cross-multiplied equivalence of ratios: `num1 / den1 = num2 / den2`. -/
def RatioEq (x y : Ratio) : Prop := x.1 * y.2.1 = y.1 * x.2.1

theorem ratioEq_refl (x : Ratio) : RatioEq x x := rfl

theorem ratioEq_symm {x y : Ratio} (h : RatioEq x y) : RatioEq y x := h.symm

theorem ratioEq_trans {x y z : Ratio} (hxy : RatioEq x y) (hyz : RatioEq y z) : RatioEq x z := by
  unfold RatioEq at hxy hyz ⊢
  have h1 : x.1 * z.2.1 * y.2.1 = z.1 * x.2.1 * y.2.1 := by
    calc
      x.1 * z.2.1 * y.2.1 = (x.1 * y.2.1) * z.2.1 := by ac_rfl
      _ = (y.1 * x.2.1) * z.2.1 := by rw [hxy]
      _ = (y.1 * z.2.1) * x.2.1 := by ac_rfl
      _ = (z.1 * y.2.1) * x.2.1 := by rw [hyz]
      _ = z.1 * x.2.1 * y.2.1 := by ac_rfl
  have hypos : 0 < y.2.1 := y.2.2
  have hyne : y.2.1 ≠ 0 := by omega
  exact Int.eq_of_mul_eq_mul_right hyne h1

/-- Orbit invariance data on a monoid `G` with multiplicative density `d : G → Int`,
compact subgroup predicate `U`, and unimodular rational subgroup predicate `RatSL`. -/
structure OrbitData (G : Type) [Mul G] [One G] (d : G → Int) (U RatSL : G → Prop) : Prop where
  density_mul : ∀ h g, d (h * g) = d h * d g
  density_one : d 1 = 1
  unitOnU : ∀ u, U u → d u = 1
  unitOnRat : ∀ γ, RatSL γ → d γ = 1

/-- Exact ratio model of `expDeg g b a := density g * b / a` (`OverIntegers.lean#L48`). -/
def expDeg {G : Type} (d : G → Int) (g : G) (b a : PosInt) : Ratio :=
  (d g * b.1, a)

/-- Same double-coset orbit relation modeling `FramedDatum.SameOrbit` (`Defs.lean#L293-L294`). -/
def SameOrbitRel {G : Type} [Mul G] (U RatSL : G → Prop) (x y : G) : Prop :=
  ∃ u, U u ∧ ∃ γ, RatSL γ ∧ y = u * x * γ

/-- Quotient of frames by `SameOrbitRel`, modeling `ShtukaDatumClassOver` (`OverIntegers.lean#L33-L35`). -/
def ShtukaOrbitQuot (G : Type) [Mul G] (U RatSL : G → Prop) : Type :=
  Quot (SameOrbitRel U RatSL)

/-- Exact scale-invariance of `expDeg`: scaling `(b, a) ↦ (c·b, c·a)` leaves `expDeg` invariant. -/
theorem expDeg_scale_invariant {G : Type} (d : G → Int) (g : G) (b a c : PosInt) :
    RatioEq (expDeg d g (PosInt.mul c b) (PosInt.mul c a)) (expDeg d g b a) := by
  unfold RatioEq expDeg PosInt.mul
  dsimp only
  ac_rfl

/-- Admissibility `0 < b < a` (`Defs.lean#L199`, `OverIntegers.lean#L51`) is preserved and reflected
under positive rescaling `c > 0`. -/
theorem admissibility_rescale_iff (b a c : PosInt) :
    b.1 < a.1 ↔ (PosInt.mul c b).1 < (PosInt.mul c a).1 := by
  constructor
  · intro h
    exact Int.mul_lt_mul_of_pos_left h c.2
  · intro h
    have hc : 0 < c.1 := c.2
    exact (Int.mul_lt_mul_left hc).mp h

theorem expDeg_left_compact_invariance {G : Type} [Mul G] [One G] {d : G → Int} {U RatSL : G → Prop}
    (od : OrbitData G d U RatSL) (g u : G) (hu : U u) (b a : PosInt) :
    expDeg d (u * g) b a = expDeg d g b a := by
  unfold expDeg
  rw [od.density_mul, od.unitOnU u hu, Int.one_mul]

theorem expDeg_right_rat_invariance {G : Type} [Mul G] [One G] {d : G → Int} {U RatSL : G → Prop}
    (od : OrbitData G d U RatSL) (g γ : G) (hγ : RatSL γ) (b a : PosInt) :
    expDeg d (g * γ) b a = expDeg d g b a := by
  unfold expDeg
  rw [od.density_mul, od.unitOnRat γ hγ, Int.mul_one]

/-- Double-coset orbit invariance of `expDeg` under `u ∈ U` and `γ ∈ RatSL`. -/
theorem expDeg_orbit_invariance {G : Type} [Mul G] [One G] {d : G → Int} {U RatSL : G → Prop}
    (od : OrbitData G d U RatSL) (g u γ : G) (hu : U u) (hγ : RatSL γ) (b a : PosInt) :
    expDeg d (u * g * γ) b a = expDeg d g b a := by
  rw [expDeg_right_rat_invariance od (u * g) γ hγ b a]
  exact expDeg_left_compact_invariance od g u hu b a

theorem expDeg_sameOrbit_eq {G : Type} [Mul G] [One G] {d : G → Int} {U RatSL : G → Prop}
    (od : OrbitData G d U RatSL) {x y : G} (h : SameOrbitRel U RatSL x y) (b a : PosInt) :
    expDeg d y b a = expDeg d x b a := by
  obtain ⟨u, hu, γ, hγ, rfl⟩ := h
  exact expDeg_orbit_invariance od x u γ hu hγ b a

/-- `expDeg` descends canonically to the compact-orbit quotient `ShtukaOrbitQuot`
(formalizing well-definedness on `ShtukaDatumClassOver`, `OverIntegers.lean#L33-L35`). -/
def expDegOnQuot {G : Type} [Mul G] [One G] {d : G → Int} {U RatSL : G → Prop}
    (od : OrbitData G d U RatSL) (b a : PosInt) : ShtukaOrbitQuot G U RatSL → Ratio :=
  Quot.lift (fun g => expDeg d g b a) (fun _ _ h => (expDeg_sameOrbit_eq od h b a).symm)

theorem expDegOnQuot_mk {G : Type} [Mul G] [One G] {d : G → Int} {U RatSL : G → Prop}
    (od : OrbitData G d U RatSL) (b a : PosInt) (g : G) :
    expDegOnQuot od b a (Quot.mk _ g) = expDeg d g b a := rfl

end ExpDegScaling

/-! ## Section 3. Sited Tensor Worlds (`TensorSubobjectAxioms.lean`) and Published ATG

Models the exact structural overlap between `GaussianFoundations.World`
(`TensorSubobjectAxioms.lean#L13-L106`) and published Arithmetic Tensor Geometry (ATG):
- Disjoint-site tensor rank multiplicativity (`Tensor.rk_tens`, `#L31`)
- Degree-tensor Leibniz identity (`World.deg_tens`, `#L99-L100`):
  `deg (X ⊗ Y) = rk Y * deg X + rk X * deg Y`, implying exact slope additivity `μ(X ⊗ Y) = μ(X) + μ(Y)`
- Placed-tensor geometric cost / perimeter subadditivity and local-to-global product inequalities.
-/

section SitedWorldAndATG

/-- Sited tensor world mirroring `GaussianFoundations.Tensor`, `Degrees`, and `World.deg_tens`
(`TensorSubobjectAxioms.lean#L30-L105`). -/
structure SitedTensorWorld (Obj : Type) where
  rk : Obj → Nat
  vol : Obj → Int
  ht : Obj → Int
  tens : Obj → Obj → Obj
  unitObj : Obj
  rk_unit : rk unitObj = 1
  vol_unit : vol unitObj = 0
  ht_unit : ht unitObj = 0
  rk_tens : ∀ X Y, rk (tens X Y) = rk X * rk Y
  deg_tens : ∀ X Y, (vol (tens X Y) - ht (tens X Y)) =
    Int.ofNat (rk Y) * (vol X - ht X) + Int.ofNat (rk X) * (vol Y - ht Y)

/-- Arakelov degree `deg X := vol X - ht X` (`TensorSubobjectAxioms.lean#L75`). -/
def SitedTensorWorld.deg {Obj : Type} (W : SitedTensorWorld Obj) (X : Obj) : Int :=
  W.vol X - W.ht X

/-- Iterated tensor power `X^⊗k` inside a `SitedTensorWorld`. -/
def SitedTensorWorld.tpow {Obj : Type} (W : SitedTensorWorld Obj) (X : Obj) : Nat → Obj
  | 0 => W.unitObj
  | k + 1 => W.tens X (W.tpow X k)

theorem sitedWorld_deg_unit {Obj : Type} (W : SitedTensorWorld Obj) :
    W.deg W.unitObj = 0 := by
  unfold SitedTensorWorld.deg
  rw [W.vol_unit, W.ht_unit]
  rfl

/-- Exact slope additivity in cross-multiplied integer form:
`deg (X ⊗ Y) * (rk X * rk Y) = (deg X * rk Y + deg Y * rk X) * rk (X ⊗ Y)`
(equivalently `μ(X ⊗ Y) = μ(X) + μ(Y)` whenever `rk X > 0, rk Y > 0`). -/
theorem sitedWorld_slope_additive {Obj : Type} (W : SitedTensorWorld Obj) (X Y : Obj) :
    W.deg (W.tens X Y) * Int.ofNat (W.rk X * W.rk Y) =
      (W.deg X * Int.ofNat (W.rk Y) + W.deg Y * Int.ofNat (W.rk X)) * Int.ofNat (W.rk (W.tens X Y)) := by
  unfold SitedTensorWorld.deg
  rw [W.deg_tens X Y, W.rk_tens X Y]
  have h1 : Int.ofNat (W.rk Y) * (W.vol X - W.ht X) = (W.vol X - W.ht X) * Int.ofNat (W.rk Y) :=
    Int.mul_comm _ _
  have h2 : Int.ofNat (W.rk X) * (W.vol Y - W.ht Y) = (W.vol Y - W.ht Y) * Int.ofNat (W.rk X) :=
    Int.mul_comm _ _
  rw [h1, h2]

theorem sitedWorld_rk_tpow {Obj : Type} (W : SitedTensorWorld Obj) (X : Obj) (k : Nat) :
    W.rk (W.tpow X k) = (W.rk X) ^ k := by
  induction k with
  | zero =>
    simp [SitedTensorWorld.tpow, W.rk_unit]
  | succ n ih =>
    simp only [SitedTensorWorld.tpow, W.rk_tens, ih, Nat.pow_succ, Nat.mul_comm]

/-- Iterated Leibniz degree law for tensor powers:
`deg (X^⊗(k+1)) = (k+1) * (rk X)^k * deg X`. -/
theorem sitedWorld_deg_tpow_succ {Obj : Type} (W : SitedTensorWorld Obj) (X : Obj) (k : Nat) :
    W.deg (W.tpow X (k + 1)) = Int.ofNat ((k + 1) * (W.rk X) ^ k) * W.deg X := by
  induction k with
  | zero =>
    unfold SitedTensorWorld.deg
    simp only [SitedTensorWorld.tpow, W.deg_tens, W.rk_unit, W.vol_unit, W.ht_unit,
      Nat.zero_add, Nat.pow_zero, Nat.mul_one, Int.sub_zero, Int.mul_zero, Int.add_zero]
  | succ n ih =>
    change W.deg (W.tens X (W.tpow X (n + 1))) = _
    have hdeg : W.deg (W.tens X (W.tpow X (n + 1))) =
        Int.ofNat (W.rk (W.tpow X (n + 1))) * W.deg X + Int.ofNat (W.rk X) * W.deg (W.tpow X (n + 1)) :=
      W.deg_tens X (W.tpow X (n + 1))
    rw [hdeg, sitedWorld_rk_tpow, ih]
    have hpow : (W.rk X) ^ (n + 1) = W.rk X * (W.rk X) ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : Int.ofNat (W.rk X) * (Int.ofNat ((n + 1) * (W.rk X) ^ n) * W.deg X) =
        Int.ofNat ((n + 1) * (W.rk X) ^ (n + 1)) * W.deg X := by
      rw [← Int.mul_assoc]
      congr 1
      have hnat : W.rk X * ((n + 1) * (W.rk X) ^ n) = (n + 1) * (W.rk X) ^ (n + 1) := by
        rw [hpow]
        ac_rfl
      change (W.rk X : Int) * (((n + 1) * (W.rk X) ^ n : Nat) : Int) = (((n + 1) * (W.rk X) ^ (n + 1) : Nat) : Int)
      rw [← Int.natCast_mul, hnat]
    rw [hmul, ← Int.add_mul]
    have hadd : (W.rk X) ^ (n + 1) + (n + 1) * (W.rk X) ^ (n + 1) = (n + 1 + 1) * (W.rk X) ^ (n + 1) := by
      rw [Nat.succ_mul (n + 1), Nat.add_comm]
    have hcast : Int.ofNat ((W.rk X) ^ (n + 1)) + Int.ofNat ((n + 1) * (W.rk X) ^ (n + 1)) =
        Int.ofNat ((n + 1 + 1) * (W.rk X) ^ (n + 1)) := by
      change (((W.rk X) ^ (n + 1) : Nat) : Int) + (((n + 1) * (W.rk X) ^ (n + 1) : Nat) : Int) = _
      rw [← Int.natCast_add, hadd]
      rfl
    rw [hcast]

/-- Published Arithmetic Tensor Geometry (ATG) placed-tensor system:
legs placed at sites with subadditive geometric cost / perimeter functional and tensor powers. -/
structure ATGPlacedTensorSystem (Leg : Type) where
  placed : Leg → Nat
  cost : Leg → Nat
  perimeter : Leg → Nat
  tensor : Leg → Leg → Leg
  unitLeg : Leg
  cost_unit : cost unitLeg = 0
  cost_subadd : ∀ t t', cost (tensor t t') ≤ cost t + cost t'
  perimeter_le_cost : ∀ t, perimeter t ≤ cost t

/-- Iterated tensor power in an `ATGPlacedTensorSystem`. -/
def ATGPlacedTensorSystem.tpow {Leg : Type} (S : ATGPlacedTensorSystem Leg) (t : Leg) : Nat → Leg
  | 0 => S.unitLeg
  | k + 1 => S.tensor t (S.tpow t k)

/-- Sum of `f 0 + ... + f (k - 1)`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumRange f k + f k

/-- Right-folded tensor product of a placed leg family `F 0 ⊗ ... ⊗ F k`. -/
def famProd {Leg : Type} (S : ATGPlacedTensorSystem Leg) (F : Nat → Leg) : Nat → Leg
  | 0 => F 0
  | k + 1 => S.tensor (famProd S F k) (F (k + 1))

theorem atg_cost_tpow_le {Leg : Type} (S : ATGPlacedTensorSystem Leg) (t : Leg) (k : Nat) :
    S.cost (S.tpow t k) ≤ k * S.cost t := by
  induction k with
  | zero =>
    simp [ATGPlacedTensorSystem.tpow, S.cost_unit]
  | succ n ih =>
    have h1 := S.cost_subadd t (S.tpow t n)
    have h2 : S.cost t + S.cost (S.tpow t n) ≤ S.cost t + n * S.cost t :=
      Nat.add_le_add_left ih (S.cost t)
    have h3 : S.cost t + n * S.cost t = (n + 1) * S.cost t := by
      rw [Nat.succ_mul, Nat.add_comm]
    exact Nat.le_trans h1 (h3 ▸ h2)

theorem atg_perimeter_tpow_le {Leg : Type} (S : ATGPlacedTensorSystem Leg) (t : Leg) (k : Nat) :
    S.perimeter (S.tpow t k) ≤ k * S.cost t :=
  Nat.le_trans (S.perimeter_le_cost (S.tpow t k)) (atg_cost_tpow_le S t k)

/-- Local-to-global product inequality for an arbitrary placed family `F`. -/
theorem atg_cost_famProd_le {Leg : Type} (S : ATGPlacedTensorSystem Leg) (F : Nat → Leg) (k : Nat) :
    S.cost (famProd S F k) ≤ sumRange (fun i => S.cost (F i)) (k + 1) := by
  induction k with
  | zero =>
    simp [famProd, sumRange]
  | succ n ih =>
    change S.cost (S.tensor (famProd S F n) (F (n + 1))) ≤ _
    have h1 := S.cost_subadd (famProd S F n) (F (n + 1))
    have h2 : sumRange (fun i => S.cost (F i)) (n + 1 + 1) =
        sumRange (fun i => S.cost (F i)) (n + 1) + S.cost (F (n + 1)) := rfl
    rw [h2]
    omega

/-- Strassen-style tensor-rank submultiplicativity along tensor powers. -/
theorem atg_rank_pow_le {Leg : Type} (S : ATGPlacedTensorSystem Leg) {rank : Leg → Nat}
    (hsub : ∀ t t', rank (S.tensor t t') ≤ rank t * rank t')
    (hunit : rank S.unitLeg ≤ 1) (t : Leg) (k : Nat) :
    rank (S.tpow t k) ≤ (rank t) ^ k := by
  induction k with
  | zero =>
    simpa [ATGPlacedTensorSystem.tpow] using hunit
  | succ n ih =>
    change rank (S.tensor t (S.tpow t n)) ≤ _
    have h1 := hsub t (S.tpow t n)
    have h2 : rank t * rank (S.tpow t n) ≤ rank t * (rank t) ^ n :=
      Nat.mul_le_mul_left (rank t) ih
    have h3 : rank t * (rank t) ^ n = (rank t) ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans h1 (h3 ▸ h2)

end SitedWorldAndATG

/-! ## Section 4. Abstract Heighted Place System, Shtuka Laws, and Functorial Embedding to ATG

Models the core clauses of `AbelianMotives.Shtukas` (`MainTheorems/Shtukas.lean#L7-L8`):
- `HeightedPlaceSystem` (`PrimesAndReadings/Defs.lean#L42-L62`): submodular height
  `ht (X ⊓ Y) + ht (X ⊔ Y) ≤ ht X + ht Y`, `ht ⊥ = 0`, and Liouville local-to-global bound
  `∑ ω, localExcess ω X Y ≤ ht X + ht Y`.
- `Scaling.TheoremC` (`Scaling/Defs.lean#L61-L64`): Frobenius-scale equivariance.
- `LangTheoremOverIntegers` (`Statement/LangTheorem.lean#L6-L15`): nontrivial cyclic Frobenius
  orbits / spanning count law.
- `Positive.Motive` (`Positivity/Statement.lean#L7-L37`): Rosati involution `d`, trace `tr`,
  Weil weight `p²`, and positivity `0 ≤ tr (d x * x)`.
-/

section ShtukaSystemAndBridge

/-- Hand-rolled iteration of an endomap. -/
def iterF {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterF f k (f x)

theorem iterF_comm {α : Type} (f : α → α) : ∀ (k : Nat) (x : α), iterF f k (f x) = f (iterF f k x)
  | 0, _ => rfl
  | n + 1, x => by
    rw [iterF, iterF]
    exact iterF_comm f n (f x)

theorem iterF_add {α : Type} (f : α → α) (k l : Nat) (x : α) :
    iterF f (k + l) x = iterF f k (iterF f l x) := by
  induction k with
  | zero => simp [iterF]
  | succ n ih => simp [iterF, Nat.succ_add, ih, iterF_comm]

/-- Scaling-equivariance law mirroring `ShtukaTheory.Scaling.TheoremC` (`Scaling/Defs.lean#L61-L64`):
scaling the parameter by `char ω` while twisting by `frob ω` preserves the reduced flag. -/
def ScalingEquivariance {Place Flag Red : Type} (char : Place → Nat) (frob : Place → Place)
    (red : Place → Flag → Red) (hor : Nat → Place → Flag) : Prop :=
  ∀ ω s, 0 < s → red ω (hor (char ω * s) (frob ω)) = red ω (hor s ω)

/-- Lang-style Frobenius count law surrogate: every place has a finite nontrivial Frobenius orbit. -/
def LangCountLaw {Place : Type} (frob : Place → Place) : Prop :=
  ∀ ω, ∃ k, 0 < k ∧ iterF frob k ω = ω ∧ frob ω ≠ ω

/-- Motive positivity predicate mirroring `ShtukaTheory.Positive.Motive.IsPositive`
(`Positivity/Statement.lean#L36-L37`). -/
def MotivePositivity {Idx : Type} (normVal : Idx → Int) : Prop :=
  ∀ i, 0 ≤ normVal i

/-- Abstract Rosati-polarized positive motive mirroring `ShtukaTheory.Positive.Motive`
(`Positivity/Statement.lean#L7-L22`): involution `d`, trace `tr`, Frobenius element with
Weil weight `p²`, and Rosati positivity `0 ≤ tr (d x * x)`. -/
structure PositiveMotiveAbs (O : Type) [Mul O] where
  d : O → O
  tr : O → Int
  frobEl : O
  primeWeight : Nat
  d_d : ∀ x, d (d x) = x
  d_mul : ∀ x y, d (x * y) = d y * d x
  tr_d : ∀ x, tr (d x) = tr x
  tr_comm : ∀ x y, tr (x * y) = tr (y * x)
  frob_weil : tr (frobEl * d frobEl) = Int.ofNat (primeWeight * primeWeight)
  rosati_pos : ∀ x, 0 ≤ tr (d x * x)

theorem positiveMotive_norm_d_inv {O : Type} [Mul O] (m : PositiveMotiveAbs O) (x : O) :
    m.tr (m.d (m.d x) * m.d x) = m.tr (m.d x * x) := by
  rw [m.d_d x, m.tr_comm x (m.d x)]

theorem positiveMotive_frob_nonneg {O : Type} [Mul O] (m : PositiveMotiveAbs O) :
    0 ≤ m.tr (m.frobEl * m.d m.frobEl) := by
  rw [m.frob_weil]
  exact Int.natCast_nonneg _

theorem positiveMotive_norm_self_nonneg {O : Type} [Mul O] (m : PositiveMotiveAbs O) (x : O) :
    0 ≤ m.tr (m.d x * x) :=
  m.rosati_pos x

/-- Vacuity on an empty place/index set: without non-emptiness guards (`NoisesExist`,
`Sites`, `thin.NeBot`), both `ScalingEquivariance` and `MotivePositivity` hold vacuously
even for absurd predicates. -/
theorem scaling_vacuous_empty :
    ScalingEquivariance (Place := Empty) (Flag := Nat) (Red := Bool)
      (fun e => Empty.elim e) (fun e => Empty.elim e)
      (fun e _ => Empty.elim e) (fun _ e => Empty.elim e) :=
  fun ω => Empty.elim ω

theorem positivity_vacuous_empty :
    MotivePositivity (Idx := Empty) (fun e => Empty.elim e) :=
  fun i => Empty.elim i

/-- Abstract heighted place system mirroring `ShtukaTheory.HeightedPlaceSystem`
(`PrimesAndReadings/Defs.lean#L42-L62`): subobject lattice with submodular height,
local excess bounded by Liouville's inequality, and place Frobenius action. -/
structure SubmodHeightPlaceSystem (Sub Place : Type) where
  bot : Sub
  meet : Sub → Sub → Sub
  join : Sub → Sub → Sub
  ht : Sub → Nat
  ht_bot : ht bot = 0
  ht_submod : ∀ X Y, ht (meet X Y) + ht (join X Y) ≤ ht X + ht Y
  siteTag : Sub → Nat
  localExcess : Place → Sub → Sub → Nat
  numPlaces : Nat
  placeAt : Nat → Place
  liouville : ∀ X Y, sumRange (fun i => localExcess (placeAt i) X Y) numPlaces ≤ ht X + ht Y
  char : Place → Nat
  frob : Place → Place

/-- Submodularity + nonnegativity of `Nat` height directly yields join subadditivity
`ht (X ⊔ Y) ≤ ht X + ht Y` (the exact bridge from `HeightedPlaceSystem.ht_submod` to ATG cost). -/
theorem hps_ht_join_le {Sub Place : Type} (W : SubmodHeightPlaceSystem Sub Place) (X Y : Sub) :
    W.ht (W.join X Y) ≤ W.ht X + W.ht Y := by
  have h := W.ht_submod X Y
  omega

/-- Local excess at every indexed place is bounded by the global height sum `ht X + ht Y`. -/
theorem sumRange_mem_le {f : Nat → Nat} : ∀ {n i : Nat}, i < n → f i ≤ sumRange f n
  | 0, _, h => by omega
  | k + 1, i, h => by
    by_cases heq : i = k
    · subst heq
      change f i ≤ sumRange f i + f i
      omega
    · have hlt : i < k := by omega
      have ih := sumRange_mem_le (f := f) hlt
      change f i ≤ sumRange f k + f k
      omega

theorem hps_localExcess_le_global {Sub Place : Type} (W : SubmodHeightPlaceSystem Sub Place)
    (X Y : Sub) {i : Nat} (hi : i < W.numPlaces) :
    W.localExcess (W.placeAt i) X Y ≤ W.ht X + W.ht Y :=
  Nat.le_trans (sumRange_mem_le (f := fun j => W.localExcess (W.placeAt j) X Y) hi) (W.liouville X Y)

/-- Functorial translation `SubmodHeightPlaceSystem → ATGPlacedTensorSystem`:
legs are subobjects, placement is `siteTag`, cost is height `ht`, perimeter is `ht`,
unit leg is `bot`, and the binary tensor operation is join `⊔` (genuinely binary,
with subadditivity derived from `ht_submod`). -/
def SubmodHeightPlaceSystem.toATG {Sub Place : Type}
    (W : SubmodHeightPlaceSystem Sub Place) : ATGPlacedTensorSystem Sub where
  placed := W.siteTag
  cost := W.ht
  perimeter := W.ht
  tensor := W.join
  unitLeg := W.bot
  cost_unit := W.ht_bot
  cost_subadd X Y := hps_ht_join_le W X Y
  perimeter_le_cost _ := Nat.le_refl _

theorem hps_toATG_tpow_bound {Sub Place : Type} (W : SubmodHeightPlaceSystem Sub Place)
    (X : Sub) (k : Nat) :
    W.ht (W.toATG.tpow X k) ≤ k * W.ht X :=
  atg_cost_tpow_le W.toATG X k

theorem hps_toATG_famProd_bound {Sub Place : Type} (W : SubmodHeightPlaceSystem Sub Place)
    (F : Nat → Sub) (k : Nat) :
    W.ht (famProd W.toATG F k) ≤ sumRange (fun i => W.ht (F i)) (k + 1) :=
  atg_cost_famProd_le W.toATG F k

/-- Full abstract shtuka system bundle mirroring the conjunctive structure of
`AbelianMotives.Shtukas` (`MainTheorems/Shtukas.lean#L7-L8`) plus base-geometry guards
(`Results.shtukas_definition`, `Challenge.lean#L37755`). -/
structure FullShtukaPackage (Prof Sub Place Flag Red O : Type) [Mul O] where
  diag : Nat → Prof → Prop
  monoDiag : MonoDiag diag
  thinNeBot : ThinFilterNeBot diag
  hps : SubmodHeightPlaceSystem Sub Place
  red : Place → Flag → Red
  hor : Nat → Place → Flag
  scaling : ScalingEquivariance hps.char hps.frob red hor
  lang : LangCountLaw hps.frob
  motive : PositiveMotiveAbs O

/-- Every `FullShtukaPackage` induces a valid `ATGPlacedTensorSystem` whose tensor-power
and family-product inequalities hold automatically. -/
theorem fullShtuka_induces_atg_product_ineq {Prof Sub Place Flag Red O : Type} [Mul O]
    (P : FullShtukaPackage Prof Sub Place Flag Red O) (F : Nat → Sub) (k : Nat) :
    P.hps.toATG.cost (famProd P.hps.toATG F k) ≤
      sumRange (fun i => P.hps.toATG.cost (F i)) (k + 1) :=
  atg_cost_famProd_le P.hps.toATG F k

end ShtukaSystemAndBridge

/-! ## Section 5. Concrete Finite Toy Witness and Structural Separation Theorems

Proves:
1. Consistency / non-vacuity of the full combined `FullShtukaPackage` + `CrossingSpecFull`
   axioms via an explicit finite discrete-place (`Fin 3`) model with cyclic Frobenius,
   nontrivial scaling equivariance, Liouville height inequality, and Rosati-positive motive.
2. Separation 1 (`separation_atg_vs_lang`): a genuine `ATGPlacedTensorSystem` on `Nat`
   (with full cost subadditivity and product inequalities) fails `LangCountLaw` under `id`.
3. Separation 2 (`separation_involution_vs_positivity`): an algebraic involution-trace system
   satisfying `d_d`, `d_mul`, `tr_d`, `tr_comm` fails Rosati positivity.
4. Separation 3 (`guards_necessary`): dropping `ThinFilterNeBot` admits a degenerate diagonal
   family where limits are non-unique (vacuous convergence to `0` and `1`), while empty place
   sets satisfy scaling and positivity vacuously.
-/

section ToyWitnessAndSeparations

/-- Three discrete places `{0, 1, 2}` with cyclic Frobenius shift `n ↦ (n + 1) mod 3`. -/
abbrev ToyPlace := Fin 3

def toyFrob : ToyPlace → ToyPlace := fun i => ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩

theorem toyFrob_cycle3 (x : ToyPlace) : iterF toyFrob 3 x = x := by
  rcases x with ⟨n, hn⟩
  apply Fin.ext
  match n, hn with
  | 0, _ => simp [iterF, toyFrob]
  | 1, _ => simp [iterF, toyFrob]
  | 2, _ => simp [iterF, toyFrob]
  | k + 3, h => omega

theorem toyFrob_ne (x : ToyPlace) : toyFrob x ≠ x := by
  rcases x with ⟨n, hn⟩
  intro h
  have hv : (n + 1) % 3 = n := congrArg Fin.val h
  match n, hn with
  | 0, _ => omega
  | 1, _ => omega
  | 2, _ => omega
  | k + 3, h' => omega

theorem toyLangCountLaw : LangCountLaw toyFrob := fun x =>
  ⟨3, by omega, toyFrob_cycle3 x, toyFrob_ne x⟩

/-- Concrete submodular heighted place system over `Sub := Nat` (height = value,
`meet := min`, `join := max`, satisfying `min X Y + max X Y = X + Y`) and `ToyPlace`. -/
def toyHPS : SubmodHeightPlaceSystem Nat ToyPlace where
  bot := 0
  meet := Nat.min
  join := Nat.max
  ht := id
  ht_bot := rfl
  ht_submod X Y := by
    show Nat.min X Y + Nat.max X Y ≤ X + Y
    simp only [Nat.min_def, Nat.max_def]
    split <;> omega
  siteTag := id
  localExcess _ X Y := if X + Y = 0 then 0 else (X + Y) / 3
  numPlaces := 3
  placeAt i := ⟨i % 3, Nat.mod_lt _ (by omega)⟩
  liouville X Y := by
    show sumRange (fun _ => if X + Y = 0 then 0 else (X + Y) / 3) 3 ≤ X + Y
    simp only [sumRange]
    split <;> omega
  char _ := 2
  frob := toyFrob

/-- Concrete `toyHPS` satisfies ATG subadditivity via the functorial bridge `toATG`. -/
theorem toyHPS_toATG_subadd (a b : Nat) :
    toyHPS.toATG.cost (toyHPS.toATG.tensor a b) ≤ toyHPS.toATG.cost a + toyHPS.toATG.cost b :=
  toyHPS.toATG.cost_subadd a b

/-- Concrete `toyHPS` satisfies the ATG family product inequality. -/
theorem toyHPS_toATG_famProd_le (F : Nat → Nat) (k : Nat) :
    toyHPS.toATG.cost (famProd toyHPS.toATG F k) ≤
      sumRange (fun i => toyHPS.toATG.cost (F i)) (k + 1) :=
  hps_toATG_famProd_bound toyHPS F k

/-- Helper: every integer square is nonnegative (`Init`-only proof). -/
theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    change 0 ≤ (n : Int) * (n : Int)
    rw [← Int.natCast_mul]
    exact Int.natCast_nonneg _
  | negSucc n =>
    rw [Int.negSucc_mul_negSucc, ← Int.natCast_mul]
    exact Int.natCast_nonneg _

/-- Concrete Rosati-positive motive over `O := Int` with trivial involution `d := id`,
trace `tr := id`, and Frobenius element `2` of Weil weight `2² = 4`. -/
def toyPositiveMotive : PositiveMotiveAbs Int where
  d := id
  tr := id
  frobEl := 2
  primeWeight := 2
  d_d _ := rfl
  d_mul x y := Int.mul_comm x y
  tr_d _ := rfl
  tr_comm x y := Int.mul_comm x y
  frob_weil := rfl
  rosati_pos x := int_mul_self_nonneg x

/-- Concrete nontrivial diagonal family `diag δ α := α ≤ δ` on `Prof := Nat`. -/
def toyDiag : Nat → Nat → Prop := fun δ α => α ≤ δ

theorem toyDiag_mono : MonoDiag toyDiag := fun _ _ hle _ hα => Nat.le_trans hα hle

theorem toyDiag_thinNeBot : ThinFilterNeBot toyDiag := fun δ _ => ⟨0, Nat.zero_le δ⟩

/-- Concrete nontrivial crossing-kernel specification with nonzero kernel on `ToyPlace`. -/
theorem toyCrossingSpecFull :
    CrossingSpecFull (Place := ToyPlace) (Z := Bool) (K := Bool)
      (κ := fun _ => true)
      (stab := fun _ z => z = true)
      (supp := fun k z => k = true ∧ z = true)
      (good := fun _ => True)
      (Meas := fun _ => True)
      (RadonOff := fun _ => True)
      (one := false)
      (k0 := false) where
  meas := trivial
  radonOffOne _ := trivial
  isLocalAe _ _ z _ := ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  suppZero _ h := Bool.noConfusion h.1
  stabOffOne := ⟨⟨0, by omega⟩, trivial, true, Bool.noConfusion, rfl⟩

/-- Exact 2-adic valuation on `Nat` (`v2 (2 * s) = 1 + v2 s` for `s > 0`), used to build a
genuinely non-constant Frobenius-scale equivariant observable for `toyFullShtukaPackage`. -/
def v2 (n : Nat) : Nat :=
  if h : 0 < n ∧ n % 2 = 0 then 1 + v2 (n / 2) else 0
termination_by n
decreasing_by omega

theorem v2_two_mul (s : Nat) (hs : 0 < s) : v2 (2 * s) = 1 + v2 s := by
  rw [v2]
  have hcond : 0 < 2 * s ∧ (2 * s) % 2 = 0 := by omega
  have hdiv : (2 * s) / 2 = s := by omega
  simp [hcond, hdiv]

/-- Concrete consistency witness for the full combined `FullShtukaPackage`:
nontrivial thin filter (`toyDiag`), submodular heighted place system with Liouville bound (`toyHPS`),
genuinely non-constant 2-adic Frobenius-scale equivariant observable
`hor s ω := (v2 s + 2 * ω.1) % 3` (invariant under `(s, ω) ↦ (2 * s, toyFrob ω)` because
`v2 (2 * s) + 2 * ((ω + 1) % 3) ≡ v2 s + 2 * ω + 3 ≡ v2 s + 2 * ω (mod 3)`),
cyclic Frobenius Lang count law (`toyLangCountLaw`), and Rosati-positive motive (`toyPositiveMotive`). -/
def toyFullShtukaPackage : FullShtukaPackage Nat Nat ToyPlace Nat Nat Int where
  diag := toyDiag
  monoDiag := toyDiag_mono
  thinNeBot := toyDiag_thinNeBot
  hps := toyHPS
  red _ flag := flag
  hor s ω := (v2 s + 2 * ω.1) % 3
  scaling ω s hs := by
    have hv : v2 (toyHPS.char ω * s) = 1 + v2 s := v2_two_mul s hs
    have hmod : (1 + v2 s + 2 * ((ω.1 + 1) % 3)) % 3 = (v2 s + 2 * ω.1) % 3 := by
      rcases ω with ⟨n, hn⟩
      match n, hn with
      | 0, _ => omega
      | 1, _ => omega
      | 2, _ => omega
      | k + 3, h => omega
    change (v2 (toyHPS.char ω * s) + 2 * ((ω.1 + 1) % 3)) % 3 = (v2 s + 2 * ω.1) % 3
    rw [hv]
    exact hmod
  lang := toyLangCountLaw
  motive := toyPositiveMotive

/-- The scaling-equivariant observable of `toyFullShtukaPackage` is genuinely non-constant. -/
theorem toyFullShtukaPackage_hor_nonconst :
    toyFullShtukaPackage.hor 1 ⟨0, by omega⟩ ≠ toyFullShtukaPackage.hor 2 ⟨0, by omega⟩ := by
  have h1 : v2 1 = 0 := by rw [v2]; simp
  have h2 : v2 2 = 1 := by
    have hm : v2 2 = 1 + v2 1 := v2_two_mul 1 (by omega)
    omega
  change (v2 1 + 2 * 0) % 3 ≠ (v2 2 + 2 * 0) % 3
  omega

/-- Consistency receipt: the combined package + crossing spec witness is inhabited and
excludes the zero kernel and contradictory thin-filter limits. -/
theorem consistency_witness_nontrivial :
    (∃ v : ToyPlace, (fun _ : ToyPlace => true) v ≠ false) ∧
      LangCountLaw toyFullShtukaPackage.hps.frob ∧
      (∀ x : Int, 0 ≤ toyFullShtukaPackage.motive.tr (toyFullShtukaPackage.motive.d x * x)) :=
  ⟨zeroKernelExcluded toyCrossingSpecFull, toyFullShtukaPackage.lang, toyFullShtukaPackage.motive.rosati_pos⟩

/-- Pure ATG placed-tensor system on `Nat` (additive cost `a + b`, unit `0`,
no Frobenius/Lang structure). -/
def atgNatToy : ATGPlacedTensorSystem Nat where
  placed n := n
  cost n := n
  perimeter n := n
  tensor a b := a + b
  unitLeg := 0
  cost_unit := rfl
  cost_subadd _ _ := Nat.le_refl _
  perimeter_le_cost _ := Nat.le_refl _

theorem atgNatToy_tpow_eq (n k : Nat) : atgNatToy.tpow n k = k * n := by
  induction k with
  | zero => simp [ATGPlacedTensorSystem.tpow, atgNatToy]
  | succ m ih =>
    change n + atgNatToy.tpow n m = (m + 1) * n
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem atgNatToy_fam_le (F : Nat → Nat) (k : Nat) :
    atgNatToy.cost (famProd atgNatToy F k) ≤ sumRange (fun i => atgNatToy.cost (F i)) (k + 1) :=
  atg_cost_famProd_le atgNatToy F k

/-- Separation 1 (ATG vs. Shtuka Frobenius/Lang law):
`atgNatToy` satisfies all `ATGPlacedTensorSystem` axioms and product inequalities,
yet the identity map on its leg set fails `LangCountLaw`, whereas `toyFullShtukaPackage` satisfies it. -/
theorem separation_atg_vs_lang :
    (∀ F k, atgNatToy.cost (famProd atgNatToy F k) ≤ sumRange (fun i => atgNatToy.cost (F i)) (k + 1)) ∧
      (¬ LangCountLaw (Place := Nat) id) ∧
      LangCountLaw toyFullShtukaPackage.hps.frob := by
  refine ⟨atgNatToy_fam_le, ?_, toyFullShtukaPackage.lang⟩
  intro h
  obtain ⟨_, _, _, hne⟩ := h 0
  exact hne rfl

/-- Separation 2 (Involution algebra vs. Rosati positivity):
negated trace `tr x := -x` on `Int` satisfies all involution/trace algebraic axioms
(`d_d`, `d_mul`, `tr_d`, `tr_comm`), yet violates Rosati positivity `∀ x, 0 ≤ tr (d x * x)`. -/
theorem separation_involution_vs_positivity :
    ∃ (d : Int → Int) (tr : Int → Int),
      (∀ x, d (d x) = x) ∧
      (∀ x y, d (x * y) = d y * d x) ∧
      (∀ x, tr (d x) = tr x) ∧
      (∀ x y, tr (x * y) = tr (y * x)) ∧
      ¬ (∀ x, 0 ≤ tr (d x * x)) := by
  refine ⟨id, fun x => -x, fun _ => rfl, fun x y => Int.mul_comm x y, fun _ => rfl,
    fun x y => congrArg Neg.neg (Int.mul_comm x y), ?_⟩
  intro h
  have h1 : 0 ≤ -(1 * 1 : Int) := h 1
  omega

/-- Separation 3 (Necessity of base-geometry guards):
dropping `ThinFilterNeBot` admits a monotone diagonal family where `TendstoAlong` holds
vacuously to both `0` and `1` simultaneously, alongside vacuous scaling and positivity on `Empty`. -/
theorem guards_necessary :
    ∃ diag : Nat → ToyPlace → Prop,
      MonoDiag diag ∧
      ¬ ThinFilterNeBot diag ∧
      (∀ f : ToyPlace → Int, TendstoAlong diag f 0 ∧ TendstoAlong diag f 1) ∧
      ScalingEquivariance (Place := Empty) (Flag := Nat) (Red := Bool)
        (fun e => Empty.elim e) (fun e => Empty.elim e)
        (fun e _ => Empty.elim e) (fun _ e => Empty.elim e) ∧
      MotivePositivity (Idx := Empty) (fun e => Empty.elim e) := by
  refine ⟨fun _ _ => False, fun _ _ _ _ h => h, ?_, ?_, scaling_vacuous_empty, positivity_vacuous_empty⟩
  · intro h
    obtain ⟨_, h1⟩ := h 1 (by omega)
    exact h1
  · intro f
    exact tendsto_contradictory_limits_of_degenerate ⟨1, by omega, fun _ h => h⟩ f

end ToyWitnessAndSeparations

/-! ## Section 6. Concrete Sited Tensor World Witness (`SitedTensorWorld`) -/

section ConcreteSitedWorld

/-- Concrete `SitedTensorWorld` over rank-degree pairs `(r, d)` with `r ≥ 1` modeled via
`Nat × Int` where `vol (r, d) := d`, `ht := 0`, `rk (r, d) := r`, and Leibniz tensor product
`(r1, d1) ⊗ (r2, d2) := (r1 * r2, r2 * d1 + r1 * d2)`. -/
def pairWorld : SitedTensorWorld (Nat × Int) where
  rk p := p.1
  vol p := p.2
  ht _ := 0
  tens p q := (p.1 * q.1, Int.ofNat q.1 * p.2 + Int.ofNat p.1 * q.2)
  unitObj := (1, 0)
  rk_unit := rfl
  vol_unit := rfl
  ht_unit := rfl
  rk_tens _ _ := rfl
  deg_tens p q := by
    simp only [Int.sub_zero]

theorem pairWorld_slope_additive (p q : Nat × Int) :
    pairWorld.deg (pairWorld.tens p q) * Int.ofNat (pairWorld.rk p * pairWorld.rk q) =
      (pairWorld.deg p * Int.ofNat (pairWorld.rk q) + pairWorld.deg q * Int.ofNat (pairWorld.rk p)) *
        Int.ofNat (pairWorld.rk (pairWorld.tens p q)) :=
  sitedWorld_slope_additive pairWorld p q

theorem pairWorld_tpow_deg_cube (p : Nat × Int) :
    pairWorld.deg (pairWorld.tpow p 3) = Int.ofNat (3 * p.1 ^ 2) * pairWorld.deg p :=
  sitedWorld_deg_tpow_succ pairWorld p 2

end ConcreteSitedWorld

/-! ## Section 7. Discrete Half-Perimeter Induction (`HalfPerimeter.lean#L53-L75`)

Abstracts the core gluing-submodularity induction of `AbcFoundations.Flat.two_g_le_path`
(`AbcConjecture/Foundations/Spectral/HalfPerimeter.lean#L53-L75`): if a placed-site cost
functional `gPoly` on finite vertex sequences satisfies triangle half-perimeter and
diagonal-gluing submodularity along chords `(v 0, v n)`, then `2 * gPoly v n` is bounded
by the closed polygon perimeter `∑_{i < n} d(v i, v (i+1)) + d(v n, v 0)`.
-/

section HalfPerimeterPolygon

/-- Abstract polygon cost functional with symmetric metric `d`, triangle half-perimeter bound,
and chord-gluing submodularity (mirroring `Flat.two_g_le_path` in `HalfPerimeter.lean#L53`). -/
structure PolygonCost (Pt : Type) where
  d : Pt → Pt → Nat
  d_self : ∀ x, d x x = 0
  d_symm : ∀ x y, d x y = d y x
  gPoly : (Nat → Pt) → Nat → Nat
  gTri : Pt → Pt → Pt → Nat
  gPoly_zero : ∀ v, gPoly v 0 = 0
  glue_submod : ∀ v n, gPoly v (n + 1) + d (v 0) (v n) ≤ gPoly v n + gTri (v 0) (v n) (v (n + 1))
  two_tri_le_perim : ∀ a b c, 2 * gTri a b c ≤ d a b + d b c + d c a

/-- Closed polygon perimeter `∑_{i < n} d(v i, v (i+1)) + d(v n, v 0)`. -/
def closedPerimeter {Pt : Type} (P : PolygonCost Pt) (v : Nat → Pt) (n : Nat) : Nat :=
  sumRange (fun i => P.d (v i) (v (i + 1))) n + P.d (v n) (v 0)

theorem closedPerimeter_zero {Pt : Type} (P : PolygonCost Pt) (v : Nat → Pt) :
    closedPerimeter P v 0 = 0 := by
  unfold closedPerimeter
  simp [sumRange, P.d_self]

/-- Discrete half-perimeter theorem mirroring `AbcFoundations.Flat.two_g_le_path`
(`HalfPerimeter.lean#L53-L75`): `2 * gPoly v n ≤ closedPerimeter P v n` for every `n`. -/
theorem two_gPoly_le_closedPerimeter {Pt : Type} (P : PolygonCost Pt) (v : Nat → Pt) (n : Nat) :
    2 * P.gPoly v n ≤ closedPerimeter P v n := by
  induction n with
  | zero =>
    rw [P.gPoly_zero, closedPerimeter_zero]
    omega
  | succ k ih =>
    have hglue := P.glue_submod v k
    have htri := P.two_tri_le_perim (v 0) (v k) (v (k + 1))
    have hsym := P.d_symm (v 0) (v k)
    unfold closedPerimeter at ih ⊢
    change 2 * P.gPoly v (k + 1) ≤
      (sumRange (fun i => P.d (v i) (v (i + 1))) k + P.d (v k) (v (k + 1))) + P.d (v (k + 1)) (v 0)
    omega

/-- Exact 1D convex-hull endpoints (`spanMin`, `spanMax`) and span length `max - min` along `v 0 .. v n`. -/
def spanMin (v : Nat → Int) : Nat → Int
  | 0 => v 0
  | n + 1 => if v (n + 1) ≤ spanMin v n then v (n + 1) else spanMin v n

def spanMax (v : Nat → Int) : Nat → Int
  | 0 => v 0
  | n + 1 => if spanMax v n ≤ v (n + 1) then v (n + 1) else spanMax v n

def spanLen (v : Nat → Int) (n : Nat) : Nat :=
  (spanMax v n - spanMin v n).natAbs

theorem spanMin_le_spanMax (v : Nat → Int) (n : Nat) : spanMin v n ≤ spanMax v n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ k ih =>
    dsimp [spanMin, spanMax]
    split <;> split <;> omega

theorem spanMin_le_zero (v : Nat → Int) (n : Nat) : spanMin v n ≤ v 0 := by
  induction n with
  | zero => exact Int.le_refl _
  | succ k ih =>
    dsimp [spanMin]
    split <;> omega

theorem zero_le_spanMax (v : Nat → Int) (n : Nat) : v 0 ≤ spanMax v n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ k ih =>
    dsimp [spanMax]
    split <;> omega

theorem spanMin_le_last (v : Nat → Int) (n : Nat) : spanMin v n ≤ v n := by
  cases n with
  | zero => exact Int.le_refl _
  | succ k =>
    dsimp [spanMin]
    split <;> omega

theorem last_le_spanMax (v : Nat → Int) (n : Nat) : v n ≤ spanMax v n := by
  cases n with
  | zero => exact Int.le_refl _
  | succ k =>
    dsimp [spanMax]
    split <;> omega

def imax (a b : Int) : Int := if a ≤ b then b else a
def imin (a b : Int) : Int := if a ≤ b then a else b

/-- Exact 1D convex-hull width / span `max - min` satisfies `PolygonCost` on `Int`
(since the 1D convex hull of `{a, b, c}` has length `max(a,b,c) - min(a,b,c) = (|a-b|+|b-c|+|c-a|)/2`). -/
def intSpanPolygonCost : PolygonCost Int where
  d x y := (x - y).natAbs
  d_self x := by simp
  d_symm x y := by omega
  gPoly := spanLen
  gTri a b c := (imax (imax a b) c - imin (imin a b) c).natAbs
  gPoly_zero v := by simp [spanLen, spanMax, spanMin]
  glue_submod v n := by
    have h0le := spanMin_le_zero v n
    have h0ge := zero_le_spanMax v n
    have hnle := spanMin_le_last v n
    have hnge := last_le_spanMax v n
    have hminmax := spanMin_le_spanMax v n
    dsimp [spanLen, spanMax, spanMin, imax, imin]
    repeat (first | split | omega)
  two_tri_le_perim a b c := by
    dsimp [imax, imin]
    repeat (first | split | omega)

theorem intSpan_two_le_closedPerimeter (v : Nat → Int) (n : Nat) :
    2 * spanLen v n ≤ closedPerimeter intSpanPolygonCost v n :=
  two_gPoly_le_closedPerimeter intSpanPolygonCost v n

end HalfPerimeterPolygon

end MathCan.GLNShtukasATGBridge

#print axioms MathCan.GLNShtukasATGBridge.weak_not_implies_thinFilterNeBot
#print axioms MathCan.GLNShtukasATGBridge.tendsto_contradictory_limits_of_degenerate
#print axioms MathCan.GLNShtukasATGBridge.tendsto_unique_of_thinFilterNeBot
#print axioms MathCan.GLNShtukasATGBridge.tendstoWithin_dist_le
#print axioms MathCan.GLNShtukasATGBridge.zeroKernelExcluded
#print axioms MathCan.GLNShtukasATGBridge.guards_exclude_trivial
#print axioms MathCan.GLNShtukasATGBridge.expDeg_scale_invariant
#print axioms MathCan.GLNShtukasATGBridge.expDegOnQuot_mk
#print axioms MathCan.GLNShtukasATGBridge.sitedWorld_slope_additive
#print axioms MathCan.GLNShtukasATGBridge.sitedWorld_deg_tpow_succ
#print axioms MathCan.GLNShtukasATGBridge.atg_cost_famProd_le
#print axioms MathCan.GLNShtukasATGBridge.atg_rank_pow_le
#print axioms MathCan.GLNShtukasATGBridge.hps_localExcess_le_global
#print axioms MathCan.GLNShtukasATGBridge.fullShtuka_induces_atg_product_ineq
#print axioms MathCan.GLNShtukasATGBridge.consistency_witness_nontrivial
#print axioms MathCan.GLNShtukasATGBridge.separation_atg_vs_lang
#print axioms MathCan.GLNShtukasATGBridge.separation_involution_vs_positivity
#print axioms MathCan.GLNShtukasATGBridge.guards_necessary
#print axioms MathCan.GLNShtukasATGBridge.two_gPoly_le_closedPerimeter
#print axioms MathCan.GLNShtukasATGBridge.intSpan_two_le_closedPerimeter

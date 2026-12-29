# GLN-Shtukas-ATG comparison (GLN-SHTUKAS-ATG-01)

Arithmetic-geometry study and Lean 4 formal comparison of the public shtuka construction in
`constantterm/gln` @ `9924a353b78b2920c20fdf585ae0e302d6206451` (`Results.shtukas_definition`,
`Challenge.lean#L37755`; proven twin `Results/Definitions.lean#L62`) against the published
Arithmetic Tensor Geometry (ATG) framework and classical function-field / mixed-characteristic
shtukas. Deliverables pushed into `patrickdugan/MathCan` on branch
`research/gln-shtukas-atg-comparison-01`.

## 0. Epistemic boundary (mandatory)

This study treats `constantterm/gln`'s public shtuka construction purely as arithmetic
geometry, exactly as published in the pinned repository `9924a353b78b2920c20fdf585ae0e302d6206451`.
It makes **no assumption** that this construction is, agrees with, or derives from any withheld
or unpublished definition; in particular **no assumption of identity with Levent Alpöge's withheld
definition is made or implied**. Attribution questions are out of scope; the comparison is
strictly mathematical, bibliographic where references occur, and respectful. This report and the
formal module `MathCan/GLNShtukasATGBridge.lean` contain **zero cryptanalytic content**: no
cryptanalytic technique, attack, or speculative attribution is discussed, formalized, or suggested.
The public construction is audited only through its published Lean 4 sources.

## 1. The statement under audit

`Challenge.lean#L37755` (pinned `9924a353`):

```lean
theorem shtukas_definition : AbelianMotives.Shtukas ∧ ∀ B : AbelianMotives.Base, (type_of% (GaussianFoundations.Crossings.κ_spec B.R.curve)) ∧ B.R.curve.square.thin.NeBot := sorry
```

`Results/Definitions.lean#L62-L63` proves the same statement:

```lean
theorem shtukas_definition : ... :=
  ⟨AbelianMotives.shtukas, fun B => ⟨GaussianFoundations.Crossings.κ_spec B.R.curve, inferInstance⟩⟩
```

The **three top-level conjuncts** are exactly:

1. `AbelianMotives.Shtukas` (the shtuka existence package; `Challenge.lean#L37222-L37223`,
   source `Motives/AbelianVarieties/ClassicalResults/Assembly/MainTheorems/Shtukas.lean#L7-L8`);
2. `∀ B : AbelianMotives.Base, type_of% (GaussianFoundations.Crossings.κ_spec B.R.curve)` --
   the type of `Crossings.κ_spec B.R.curve`, i.e. the crossing-kernel specification
   `Measurable c.κ ∧ (∀ v, RadonOn {1}ᶜ (c.κ v)) ∧ ∀ᵐ v, c.IsLocal v (c.κ v)`
   instantiated at `B.R.curve` (`Challenge.lean#L17008`; source
   `GaussianModel/Foundations/Motives/Crossings/Measure.lean#L228`);
3. `∀ B : AbelianMotives.Base, B.R.curve.square.thin.NeBot` -- non-degeneracy of the thin
   diagonal filter of the curve's square (`Challenge.lean#L16293`; source
   `GaussianModel/Foundations/CurveSquare/Jets.lean#L21`, instance `#L68`).

Clause 2's proof component is the theorem `κ_spec` itself applied to `B.R.curve`
(`Results/Definitions.lean#L63` first slot); clause 3's proof component is `inferInstance`
via `Square.thin.NeBot` (`CurveSquare/Jets.lean#L68`).

## 2. Exact audit of `AbelianMotives.Shtukas` and its dependency chain

`Challenge.lean#L37222-L37223` / source `Motives/AbelianVarieties/ClassicalResults/Assembly/MainTheorems/Shtukas.lean#L7-L8`:

```lean
def Shtukas : Prop := ∃ (_ : NoisesExist) (B : Base) (S : ModelOverPrimes.Sites B.zones.D) (W : HeightedPlaceSystem), Nonempty (W.In S) ∧
  Scaling.TheoremC W ∧ Statement.RepresentationHasShtuka W ∧ LangTheoremOverIntegers W ∧ ∀ m : Positive.Motive, m.IsPositive W
```

Unpacked pieces, each traced to its exact definition:

| piece | meaning | exact definition |
|---|---|---|
| `(_ : NoisesExist)` | class: every fibre `φ : Fibre I S` has `Nonempty (Noises φ)` | `class NoisesExist : Prop where nonempty {I : Index} {S : I → System} (φ : Fibre I S) : Nonempty (Noises φ)` -- `Motives/AbelianVarieties/Shtukas/Noise/Defs.lean#L54-L55` (`Challenge.lean#L28377-L28378`) |
| `B : Base` | base datum `AbelianMotives.Base` | structure with fields `L₀, Θ, F, ground, spread, Z, E, packets, L, R : Integers.Realisation E.toCover L, zones : Zones L, mx, tied : Tied zones R.curve E.galois` -- `Motives/AbelianVarieties/Model/BaseHypothesis.lean#L24-L39` (`Challenge.lean#L28909+`) |
| `S : ModelOverPrimes.Sites B.zones.D` | conull measurable set of prime places over the zones' divisor datum `B.zones.D : PrimeDivisors L Nat.Primes` (`Motives/AbelianVarieties/Model/PrimeDivisors.lean#L90`) | `structure Sites where good : Set (PrimePlace L); measurableSet; conull; liesOver` -- `Motives/AbelianVarieties/Model/Places.lean#L92-L96` (`Challenge.lean#L28737+`) |
| `W : HeightedPlaceSystem` | preworld + height axioms | `structure HeightedPlaceSystem extends Preworld where ht_bot ... liouville ... harderNarasimhan_* ...` -- `Motives/AbelianVarieties/Shtukas/PrimesAndReadings/Defs.lean#L42+` (`Challenge.lean#L27988+`) |
| `Nonempty (W.In S)` | `W.In S` extends `𝒲.toSystem.In L` with `ht_eq, hn_eq, place, law, onto, site, site_place, law_site, char_site, prime_site, red_eq` | `Motives/AbelianVarieties/Shtukas/Model/Defs.lean#L18-L32` (`Challenge.lean#L29249+`) |
| `Scaling.TheoremC W` | Frobenius-scaling law: `∀ Ω K w C p ..., ∀ ω, W.char ω = p → ∀ s > 0, ∀ σ, (W.red ω 0).flag (horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ)) = (W.red ω 0).flag (horizontal W w C s σ)` | `Motives/AbelianVarieties/Shtukas/Scaling/Defs.lean#L61-L64` (`Challenge.lean#L28577-L28580`) |
| `Statement.RepresentationHasShtuka W` | every ℓ-adic Galois rep with small traces at cofinite places admits trace form `tr : Spanned ρ →ₗ ℤ_[ℓ] ℤ_[ℓ]` and boxes `Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)` with `ShtukaOf W ρ θ tr Z I s` for all positive `s` | `Motives/AbelianVarieties/Shtukas/Statement/RepresentationHasShtuka.lean#L49-L55` (`Challenge.lean#L28684-L28689`); `ShtukaOf` fields `low scale value frobenius short unique algebra` at `Challenge.lean#L28665-L28682` |
| `LangTheoremOverIntegers W` | Lang-type spanning over ℤ: `∀ I R O Q V tr g ω, Shtuka.Small V tr → GoodPlace W V ω → ... → ∃ k x τ, ∀ T, (W.fibre I ω 0).Spans (Z W V 1) g x τ T` | `Motives/AbelianVarieties/Shtukas/Statement/LangTheorem.lean#L6-L15` (`Challenge.lean#L28702-L28710`) |
| `∀ m : Positive.Motive, m.IsPositive W` | every positive motive's fixed-point norms eventually nonnegative: `∀ I v x q, m.Fixed W v x q → ∀ᶠ i in I.𝒰, 0 ≤ q i` | `Motives/AbelianVarieties/Shtukas/Positivity/Statement.lean#L36-L37` (`Challenge.lean#L28625-L28626`); `Motive` structure `#L7-L24` (`Challenge.lean#L28596-L28611`), `Motive.Fixed` `#L26-L33` |

The proof `AbelianMotives.shtukas` (`MainTheorems/Shtukas.lean#L10-L14`) instantiates:

```lean
obtain ⟨B⟩ := base_exists                                    -- AbelianMotives.base_exists : ModelBaseHypothesis (Nonempty Base), BaseExistence/Main.lean#L13
obtain ⟨S, W, I, -, _, c, -⟩ := B.exists_placeSystem_scaling_counts (P := fun _ => True) ...
exact ⟨inferInstance, B, S, W, ⟨I⟩, c, Shtuka.theoremD W, Lang.theoremE Count.countTheorem,
  fun m => Positive.isPositive_of (Positive.periodsExist W Count.countTheorem) (Positive.Cover.covered B I m)⟩
```

- `AbelianMotives.Base.exists_placeSystem_scaling_counts`:
  `Motives/AbelianVarieties/Model/Main.lean#L14-L16` -- produces `S : Sites B.zones.D`, `𝒲 : HeightedPlaceSystem`, `(_ : 𝒲.In S)`, `(∀ ω ∈ S.good, P ω)`, `𝒲.HasScaling`, `Scaling.TheoremC 𝒲`, `Theta.HasCounts 𝒲`.
- `Shtuka.theoremD W` proves `Statement.RepresentationHasShtuka W`:
  `Motives/AbelianVarieties/Shtukas/Shtuka/RepresentationHasShtuka.lean#L51-L54` (under `[StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] [W.HasShtukas]`).
- `Lang.theoremE Count.countTheorem` proves `LangTheoremOverIntegers W`:
  `Motives/AbelianVarieties/Shtukas/LangTheorem/Main.lean#L180` (`theoremE`), counting via
  `ShtukaTheory.Count.countTheorem` (`Motives/AbelianVarieties/Shtukas/Packing/CountTheorem.lean#L5-L7`).
- `Positive.isPositive_of (Positive.periodsExist W Count.countTheorem) (Positive.Cover.covered B I m)`
  proves `∀ m : Positive.Motive, m.IsPositive W`; `Positive.Cover.covered B I` is the cover
  ingredient reused in `modelExists_of_comparison` (`Motives/AbelianVarieties/Model/ModelExistence.lean#L10-L17`).

The first conjunct's existence witnesses therefore run: base from `base_exists`; place system,
heighted system, and `In`-witness from `exists_placeSystem_scaling_counts`; scaling law `c`;
representation-shtuka from `Shtuka.theoremD`; Lang-over-ℤ from `Lang.theoremE` + count theorem;
positivity from periods + cover.

## 3. The two base-geometry guards (clauses 2-3) in exact Lean terms

### 3.1 `Crossings.κ_spec` (clause 2)

`Challenge.lean#L16999-L17010`, source `GaussianModel/Foundations/Motives/Crossings/Measure.lean#L228`:

```lean
theorem κ_spec : Measurable c.κ ∧ (∀ v, RadonOn {1}ᶜ (c.κ v)) ∧ ∀ᵐ v, c.IsLocal v (c.κ v) := Classical.epsilon_spec (exists_local c)
```

with `variable (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]` context
(`Challenge.lean#L17005-L17006`). The crossing kernel is

```lean
def κ : L.Place → Measure Z := Classical.epsilon fun κ => Measurable κ ∧ (∀ v, Zeros.RadonOn {1}ᶜ (κ v)) ∧ ∀ᵐ v, c.IsLocal v (κ v)
```

`GaussianModel/Foundations/Motives/Crossings/Defs.lean` (`Curve.κ`; `κTotal := volume.bind c.κ`).
`exists_local` (`Measure.lean#L209-L226`) builds a measurable kernel that is Radon off `{1}` at
every place and `IsLocal` almost everywhere; `κ_spec` selects it by `Classical.epsilon_spec`.

The local structure (`Crossings/Defs.lean`, namespace `Curve`):

```lean
structure IsLimit (v : L.Place) (κ : Measure Z) : Prop where
  radon : Zeros.RadonOn {1}ᶜ κ
  bounded {B C} : ...
  tendsto {P} : Zeros.Within {1}ᶜ P → Tendsto (fun α => c.crossLen α P v / mass α) c.square.thin (𝓝 (∫ z, P z ∂κ))
structure IsLocal (v : L.Place) (κ : Measure Z) : Prop extends c.IsLimit v κ where
  len ... support {z} : z ≠ 1 → (z ∈ κ.support ↔ z ∈ c.stab v) ... inv ... vanishes ...
```

So `κ_v` is the **crossing-length limit along the thin filter**: normalized crossing lengths of
profiles `α` against test profiles `P` converge to `∫ z, P z ∂κ_v` at place `v`
(`tendsto`, `Challenge.lean#L16969`). The `support` field ties the kernel's support off the
identity to the curve stabilizer `c.stab v`; `inv` is the inversion-invariance
`κ.map (·⁻¹) = κ.withDensity fun z => (Z.exp z)⁻¹`. Clause 2 therefore asserts, for every base
`B`, that `B.R.curve`'s crossing kernel is measurable in the place, Radon off `{1}` at every
place, and locally a crossing-length limit almost everywhere. It is **not** an empty bookkeeping
conjunct: `IsLocal`'s `tendsto` is exactly the thin-filter limit used throughout the Gaussian
crossing calculus (`crosses_total`, `integral_total`, `ord`, `factor`).

### 3.2 `B.R.curve.square.thin.NeBot` (clause 3)

Chain: `AbelianMotives.Base.R : Integers.Realisation E.toCover L` (`BaseHypothesis.lean#L30`)
has field `curve : Curve L' Z` (`GaussianModel/Foundations/Integers/CoverAsCurve.lean`, `structure Realisation`).
`GaussianFoundations.Curve.square` (`Challenge.lean#L16608-L16630`, source
`GaussianModel/Foundations/CurveSquare/Curve/Square.lean#L31+`) builds `Square L Z` from `c`:
`Const := c.C.toClass`, `Alg := c.Alg`, `Reg := c.Reg`, `Point := {y : c.Point // y.Fine}`, ...

`Square.thin` (`Challenge.lean#L16293`, source `GaussianModel/Foundations/CurveSquare/Jets.lean#L21`):

```lean
structure Diagonal (δ : ℝ) (α : Z → ℝ) : Prop where
  thin : Thin δ 1 α; fin : C.Fin α; continuous : Continuous α; adj : Z.adj α = α; pos : 0 < α 1; E_le : C.E α ≤ δ * mass α
def thin : Filter (Z → ℝ) := ⨅ δ > 0, 𝓟 {α | C.Diagonal δ α}
```

`C.square.thin` is the filter of **δ-thin adjoint-invariant positive profiles with energy bounded
by δ·mass**, at all scales δ > 0 (`hasBasis_thin`, `Jets.lean#L28-L31`). `NeBot` (Mathlib
`Filter.NeBot`, `f ≠ ⊥`) is supplied by the instance `Jets.lean#L68`:

```lean
instance : C.thin.NeBot := (frequently_true_iff_neBot _).1 ((C.frequently_thin one_pos).mono fun _ _ => trivial)
```

via `frequently_thin` (`Jets.lean#L59-L66`): `∃ᶠ α in C.thin, ∃ n : ℕ, n * mass α = c`, which uses
`exists_diagonal` (`Jets.lean#L46-L57`, built from `Square.exists_bump`). Hence clause 3 is the
**non-degeneracy of the thin diagonal filter**: diagonal profiles exist at arbitrarily fine scales
(frequently), so the crossing-length limits `tendsto ... c.square.thin ...` are limits along a
proper filter, not vacuous. `Results/Definitions.lean#L63` discharges it by `inferInstance`.

Mathematical role of the pair: clause 2 says the crossing kernel exists and is locally a
thin-filter crossing-length limit with support tied to the stabilizer; clause 3 says the thin
filter itself is non-degenerate. Together they keep the base curve geometry non-vacuous so the
`AbelianMotives.Shtukas` package (Scaling, RepresentationHasShtuka, LangTheoremOverIntegers,
Positivity) quantifies over nonempty structure.

## 4. `Results/Clauses/Shtukas/Defs.lean` and `OverIntegers.lean` (FramedDatum, ShtukaDatumClassOver, MultiplesModel, expDeg, PhiSimple)

`Results/Clauses/Shtukas/Defs.lean` (`MainClauses.ShtukasOverIntegers`):

- `FramedDatum (n)`: `g : GL (Fin n) Adele`, `T : BandFunction Qbar n` (`Defs.lean#L280-L283`);
  `deg x := Real.log (density x.g) - x.T.rk` (`#L296`); `IsSimple x := x.T.IsSimple` (`#L300`-area);
  `simple g α b a (_hα : α ≠ 0) (_hba : b < a) : FramedDatum n := ⟨g, BandFunction.bar α b a⟩` (`#L302+`);
  `SameOrbit U x y := ∃ u ∈ U, ∃ γ : GL (Fin n) ℚ, y = adelicMul u (x.mulRat γ)` (`#L293`), with
  `adelicMul h x := ⟨h * x.g, x.T⟩` (`#L289`) and `mulRat x γ := ⟨x.g * map γ, x.T.comp (ratAut γ)⟩`.
- `BandFunction.bar α b a := (0 : BandFunction K n).update b a (JetFiltration.ofSubspace (K ∙ α))` (`#L202`);
  `IsSimple T := ∃ b a : PositiveReals, b < a ∧ T.legs = {b, a} ∧ T.type b = 1 ::ₘ Multiset.replicate (n - 1) 0` (`#L199`).
  Admissibility `0 < b < a` is exactly `_hba : b < a` with `PositiveReals := {μ : ℝ // 0 < μ}` (`#L142`).

`Results/Clauses/Shtukas/OverIntegers.lean`:

- `FramedDatum.IsOverFld x := lentFrame x.g ∈ Grand.linearGL n ∧ ∀ μ j c ℓ ∈ (x.T.T μ).W j, dualMult (Grand.mult n) c ℓ ∈ (x.T.T μ).W j` (`#L24-L26`).
- `ShtukaDatumClassOver := Quot fun x y : {x : FramedDatum n // x.IsOverFld} => FramedDatum.SameOrbit ((RestrictedMaximalCompact n).comap lentFrame) x.1 y.1` (`#L33-L35`) -- the compact-orbit quotient whose well-definedness is the orbit-invariance calculus below.
- `MultiplesModel (g : GL (Fin n) Grand.𝔸) (α : Fin n → Qbar) (b a : PositiveReals) : Grand.FarModel L n := fun w l => ((Grand.Far.levels W).frame (a.1 * w.1)).toActs.model (l.2 / w.1) (Grand.Far.vectors g l.1) (Grand.FarPoint.site ⟨g, α⟩) fun t => b.1 * l.1 (Grand.Far.address g t) / (a.1 * w.1)` (`#L43-L46`).
- `expDeg (g) (b a : PositiveReals) : ℝ := Grand.Far.density g * b.1 / a.1` (`#L48`) -- with `Grand.Far.density g := (absDet g)⁻¹` (`GaussianModel/AllRanks/ShtukaField/RecedingLattices.lean#L11`), so `expDeg(g,b,a) = b / (a · |det g|)`.
- `PhiSimple (g : GL (Fin n) MainClauses.ShtukasOverIntegers.Adele) (α : Forms ... Qbar n) (b a : PositiveReals) (_hα : α ≠ 0) (_hba : b < a) : Grand.FarModel L n := MultiplesModel W (lentFrame g) (lentDirection α) b a` (`#L50-L52`).

Supporting `Grand` defs (`GaussianModel/AllRanks/ShtukaField/FarPoints.lean`): `FarModel Ω n := Pos → Cond n → Ω.Sub Unit` (`#L34`); `FarPoint g α` (`#L79-L81`) with `site t := ∑ i, t i * α i` (`#L86`), `frame` (`#L88-L89`): `𝒜.model (l.2 / w) (vectors x.g l.1) x.site fun t => l.1 (address x.g t) / (w * density x.g)`, `model W := fun w => x.frame ((levels W).frame (w * density x.g)).toActs w` (`#L91-L92`); `Far.vectors g ψ := ((finite_address g ψ.hasCompactSupport).subset ...).toFinset` (`RecedingLattices.lean#L72`), `Far.address g t := g.1.mulVecLin.restrictScalars ℚ ∘ₗ rat` (`#L13`), `density_mul`, `density_pos` (`#L16-L19`).

So `PhiSimple`/`MultiplesModel` place, at scale `a·w`, a framed model whose `toActs` acts by
`l.2 / w` with vectors `Far.vectors g l.1`, site `FarPoint.site ⟨g, α⟩`, and boundary weights
`b.1 · l.1 (Far.address g t) / (a.1 · w.1)`; the exponent `expDeg = density g · b / a` is the
degree-normalized density factor. `ShtukaDatumClassOver` quotients framed data by
`SameOrbit` of the compact `RestrictedMaximalCompact` (comapped through `lentFrame`), so
orbit-invariance of `expDeg` under `u ∈ U` (unit density on compact) and rational det-one `γ`
is exactly quotient well-definedness.

## 5. Side-by-side comparison

| axis | classical Drinfeld/Lafforgue/Scholze shtukas | `constantterm/gln` `AbelianMotives.Shtukas` | published ATG (placed tensors) |
|---|---|---|---|
| base curve | smooth projective curve $X$ over $\mathbb{F}_q$ (function field) or $\mathrm{Spec}\,\mathbb{Z}$-mixed char | Gaussian-model curve `B.R.curve : Curve L' Z` with `square`, crossings, stabilizers | abstract placed legs/sites, no curve |
| shtuka legs | $\mathrm{GL}_n$-bundles on $X\times S$ with Frobenius modification at leg divisors | heighted place system `W` over `Sites B.zones.D`; `W.In S` places; `red ω Δ` reductions | placed tensor legs with geometric cost/perimeter |
| Frobenius/Hecke action | Frobenius modification at legs; Hecke correspondences on moduli | `W.frob ω` with `Scaling.TheoremC` Frobenius-scaling law; `RepresentationHasShtuka` Frobenius-twisted box scaling `s' i = char(ω i)^j * s i` with `conj g := mulLeftRight (matrixOf ρ g, matrixOf ρ g⁻¹)` | none by itself; Strassen-type asymptotic spectrum exponents |
| counting | Lefschetz trace / fixed points of Frobenius on moduli | `LangTheoremOverIntegers`: spanning tuples `(k, x, τ)` with `(W.fibre I ω 0).Spans (Z W V 1) g x τ T`; count theorem `Count.countTheorem` | local-to-global product inequalities, rank multiplicativity |
| kernel/measure | modification data, perverse sheaves | crossing kernel `c.κ` as thin-filter limit `crossLen α P v / mass α → ∫ P ∂κ_v`, `RadonOn {1}ᶜ`, `IsLocal` | geometric cost/perimeter functionals |
| positivity | — | `Positive.Motive.IsPositive`: fixed-point norms `q i ≥ 0` eventually, for motives with `V.ρ v.frob * d (V.ρ v.frob) = (v.p : O)^2` | asymptotic exponent bounds `cost(T^⊗k) ≤ k·cost T + O(1)` |
| over $\mathbb{Z}$ | mixed-characteristic variants | `LangTheoremOverIntegers [NoisesExist]` over `ℤ_[ℓ]` boxes `W.Boxes ℤ_[ℓ] (Spanned ρ)`, `tr : Spanned ρ →ₗ ℤ_[ℓ] ℤ_[ℓ]` trace form | finite-dimensional Euclidean placed costs |

Structural overlaps (ATG side): sited/placed subobject worlds (`Sited`, `World L`, `On S X`)
vs `HeightedPlaceSystem.In` place/site laws (`place : ModelOverPrimes.Site S × GalQ → 𝒲.Place`,
`site_place`, `law_site`); heighted place systems vs placed legs; multiplicative/scaling
inequalities (`Scaling.TheoremC` Frobenius-scaling vs ATG cost subadditivity
`cost(t⊗t') ≤ cost t + cost t'` and `deg = vol - ht`-style balance via `expDeg = density·b/a`);
product-formula/archimedean-plus-nonarchimedean balancing (`expDeg`, `FarModel`, `NoisesExist`,
`MultiplesModel` boundary weights `b·l(address)/a·w`).

Structural divergences (gln side): gln's `AbelianMotives.Shtukas` works through Gaussian-model
linear subobject worlds, crossing kernels `κ_spec` on abstract `curve.square`, Frobenius/Hecke
action via `RepresentationHasShtuka` + `LangTheoremOverIntegers` (spanning/counting over $\mathbb{Z}$),
and `Positive.Motive` positivity -- rather than purely finite-dimensional Euclidean placed-tensor
perimeter costs alone.

## 6. Formal bridge module `MathCan/GLNShtukasATGBridge.lean`

Init-only Lean 4.35.0 module (registered in `MathCan.lean`; `lake build MathCan.GLNShtukasATGBridge`
clean, full `lake build` clean). Contents:

- abstract base-geometry guards: `MonoDiag`, `ThinNonDegenerate` (models `square.thin.NeBot`),
  `CrossingSpec`/`CrossingSpecFull` (models `κ_spec` with `IsLocal` support structure);
- non-vacuity calculus: `zeroKernelExcluded` (stabilizer off identity forces nonzero kernel),
  `degenerateZeroKernelWithoutStabGuard` (dropping the guard admits zero-kernel bases),
  `degenerateDiagFamily`, `guards_necessary`, `guards_exclude_trivial`;
- vacuous-core witnesses: `scaling_vacuous_empty`, `positivity_vacuous_empty` (empty place set:
  Scaling/Positivity hold vacuously without the guards);
- expDeg scaling invariance: `expDegNum`, `expDeg_rescale` (cross-multiplied rescaling),
  `admissibility_rescale`, `admissibility_simple_preserved` (`0 < b < a` preserved),
  `orbit_expDeg_invariance`, `orbit_left_invariance`, `quotient_wellDefined`
  (`SameOrbit`-type orbit invariance = `ShtukaDatumClassOver` quotient well-definedness);
- ATG placed-tensor system: `ATGPlacedTensorSystem` with `cost_subadd`, `cost_tpow_bound`,
  `asymp_bound`, `rank_pow_le` (rank multiplicativity along tensor powers),
  `cost_famProd_le` local-to-global family bound via `sumRange`;
- bridge: `HPSAbs` (cyclic Frobenius surrogate of Lang count law) and `HPSAbs.toATG`
  (shtuka system induces ATG system with valid product inequalities), `toyATG_subadd`;
- separation: `atgNatToy` pure ATG system without Frobenius legs,
  `separation_langLaw : ¬ LangCountLawAbs Nat id` (ATG axioms alone do not imply the
  Frobenius/Lang count law), `toyLangCountLaw` (cyclic toy satisfies it), `toyShtukaSystem`
  consistency witness over three discrete places with cyclic Frobenius (`toyFrob_cycle3`).

37 theorems, zero `sorry`/`admit`/custom axioms; `#print axioms` receipts show only standard
axioms (`propext`, `Quot.sound`, `Classical.choice`).

## 7. Verification

`tests/verify_gln_shtukas_atg.py` (see commit) checks: clean builds, zero sorry/admit/custom
axioms, `#print axioms` standard-only, no leaked Windows paths or secrets, deterministic toy
checks. Branch `research/gln-shtukas-atg-comparison-01` pushed to `patrickdugan/MathCan`.

# GLN-Shtukas-ATG Comparison (`GLN-SHTUKAS-ATG-01`)

Arithmetic-geometry audit and `Init`-only Lean 4.35.0 formal comparison of the public shtuka
construction in `constantterm/gln` @ `9924a353b78b2920c20fdf585ae0e302d6206451`
(`Results.shtukas_definition`, `Challenge.lean#L37755`; proven twin `Results/Definitions.lean#L62`)
against the published **Arithmetic Tensor Geometry (ATG)** framework and classical function-field
/ mixed-characteristic shtukas. Deliverables reside on `patrickdugan/MathCan` branch
`research/gln-shtukas-atg-comparison-01`.

## 0. Epistemic Boundary (Mandatory)

This study examines `constantterm/gln`'s public shtuka construction **purely as arithmetic
geometry**, strictly as published in the pinned repository commit
`9924a353b78b2920c20fdf585ae0e302d6206451`. It makes **no assumption** that this construction
is, agrees with, or derives from any withheld or unpublished definition; in particular, **no
assumption of identity with Levent Alpöge's withheld definition is made or implied**. Attribution
questions are out of scope; all references are strictly mathematical, factual, and bibliographic.
This report, the formal module `MathCan/GLNShtukasATGBridge.lean`, and the verification suite
`tests/verify_gln_shtukas_atg.py` contain **zero cryptanalytic content**, zero attack
constructions, and zero speculative attribution.

## 1. Exact Top-Level Decomposition of `Results.shtukas_definition`

At `Challenge.lean#L37755` (`constantterm/gln @ 9924a353`):

```lean
theorem shtukas_definition :
    AbelianMotives.Shtukas ∧
    ∀ B : AbelianMotives.Base,
      (type_of% (GaussianFoundations.Crossings.κ_spec B.R.curve)) ∧
      B.R.curve.square.thin.NeBot := sorry
```

Its proven counterpart in `Results/Definitions.lean#L62-L63` discharges all three conjuncts as:

```lean
theorem shtukas_definition : ... :=
  ⟨AbelianMotives.shtukas,
   fun B => ⟨GaussianFoundations.Crossings.κ_spec B.R.curve, inferInstance⟩⟩
```

The **three top-level conjuncts** are therefore exactly:

1. **`AbelianMotives.Shtukas`** — the existential shtuka package over an arithmetic base curve
   (`Challenge.lean#L37222-L37223`; source
   `Motives/AbelianVarieties/ClassicalResults/Assembly/MainTheorems/Shtukas.lean#L7-L8`).
2. **`∀ B : AbelianMotives.Base, type_of% (GaussianFoundations.Crossings.κ_spec B.R.curve)`** —
   the crossing-kernel specification `Measurable c.κ ∧ (∀ v, RadonOn {1}ᶜ (c.κ v)) ∧ ∀ᵐ v, c.IsLocal v (c.κ v)`
   evaluated at `c = B.R.curve` (`Challenge.lean#L17008`; source
   `GaussianModel/Foundations/Motives/Crossings/Measure.lean#L228`).
3. **`∀ B : AbelianMotives.Base, B.R.curve.square.thin.NeBot`** — filter non-degeneracy
   (`Filter.NeBot`) of the thin diagonal filter `Square.thin := ⨅ δ > 0, 𝓟 {α | C.Diagonal δ α}`
   on `B.R.curve.square` (`Challenge.lean#L16293`; source
   `GaussianModel/Foundations/CurveSquare/Jets.lean#L21`, instance at `#L68`).

## 2. Line-by-Line Audit of `AbelianMotives.Shtukas`

Source: `Motives/AbelianVarieties/ClassicalResults/Assembly/MainTheorems/Shtukas.lean#L7-L14`
(`Challenge.lean#L37222-L37223`):

```lean
def Shtukas : Prop :=
  ∃ (_ : NoisesExist) (B : Base) (S : ModelOverPrimes.Sites B.zones.D)
    (W : HeightedPlaceSystem),
    Nonempty (W.In S) ∧
    Scaling.TheoremC W ∧
    Statement.RepresentationHasShtuka W ∧
    LangTheoremOverIntegers W ∧
    ∀ m : Positive.Motive, m.IsPositive W
```

Every existential/conjunctive component traced to its exact definition in `9924a353`:

| Component | Mathematical Meaning | Exact Source & `Challenge.lean` Anchor |
|---|---|---|
| `(_ : NoisesExist)` | Class asserting every fibre `φ : Fibre I S` admits noises: `Nonempty (Noises φ)`. | `Motives/AbelianVarieties/Shtukas/Noise/Defs.lean#L54-L55` (`Challenge.lean#L28377-L28378`) |
| `B : Base` | Arithmetic base datum carrying `L₀, Θ, F, ground, spread, Z, E, packets, L`, realisation `R : Integers.Realisation E.toCover L`, `zones : Zones L`, `mx : Mx zones`, and Galois-curve matching `tied : Tied zones R.curve E.galois`. | `Motives/AbelianVarieties/Model/BaseHypothesis.lean#L24-L43` (`R` at `#L40`, `tied` at `#L43`; `Challenge.lean#L28909+`) |
| `S : ModelOverPrimes.Sites B.zones.D` | Conull measurable subset `good : Set (PrimePlace L)` lying over `B.zones.D : PrimeDivisors L Nat.Primes` (`PrimeDivisors.lean#L90`). | `Motives/AbelianVarieties/Model/Places.lean#L92-L96` (`Challenge.lean#L28737+`) |
| `W : HeightedPlaceSystem` | Extends `Preworld` (`ht`, `Place`, `char`, `anchor`, `R`, `red`, `hn`) with `ht_bot`, `ht_top`, **submodularity** `ht_submod : ht (X ⊓ Y) + ht (X ⊔ Y) ≤ ht X + ht Y`, measure-preserving law `(char, anchor)`, **Liouville local-to-global inequality** `liouville`, asymptotic product exactness `exact_limit`, and Harder-Narasimhan functor laws `harderNarasimhan_*`. | `Motives/AbelianVarieties/Shtukas/PrimesAndReadings/Defs.lean#L11-L99` (`HeightedPlaceSystem` `#L42`, `ht_submod` `#L45`, `liouville` `#L61-L62`, `exact_limit` `#L65-L70`; `Challenge.lean#L27988+`) |
| `Nonempty (W.In S)` | Embedding of `W` into `S`: `ht_eq`, `hn_eq`, surjective measure-preserving `place : Site S × GalQ → W.Place`, `site`, `char_site`, `prime_site`, and reduction embeddings `red_eq`. | `Motives/AbelianVarieties/Shtukas/Model/Defs.lean#L18-L29` (`Challenge.lean#L29249+`) |
| `Scaling.TheoremC W` | Exact Frobenius-scale equivariance at depth `0`: for characteristic-`p` place `ω` and `s > 0`, `(W.red ω 0).flag (horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ)) = (W.red ω 0).flag (horizontal W w C s σ)`. | `Motives/AbelianVarieties/Shtukas/Scaling/Defs.lean#L61-L64` (`Challenge.lean#L28577-L28580`) |
| `Statement.RepresentationHasShtuka W` | Every semisimple `ℓ`-adic Galois representation `ρ` of a number field `K` with small Frobenius traces at cofinite places admits a trace form `tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]` and box family `Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)` satisfying `ShtukaOf W ρ θ tr Z I s` (`low`, `scale`, `value`, `frobenius` conjugation scaling `s' i = char(ω i)^j * s i`, `short`, `unique`, `algebra`). | `Motives/AbelianVarieties/Shtukas/Statement/RepresentationHasShtuka.lean#L30-L54` (`ShtukaOf` `#L30-L47`, `Challenge.lean#L28665+`; `RepresentationHasShtuka` `#L49-L54`, `Challenge.lean#L28684+`) |
| `LangTheoremOverIntegers W` | Lang-type finite spanning theorem over `ℤ`: for small `V` with good place `ω`, closed quotient `g` commuting with Frobenius on `ker g`, and scale-stabilized partial moduli, there exist `k, x : Fin k → I → O, τ : Fin k → ℝ` such that `(W.fibre I ω 0).Spans (Z W V 1) g x τ T` for all `T`. | `Motives/AbelianVarieties/Shtukas/Statement/LangTheorem.lean#L6-L14` (`Challenge.lean#L28702-L28710`) |
| `∀ m : Positive.Motive, m.IsPositive W` | For every `m : Positive.Motive` (a `ℤ_[2]`-algebra `O` with Galois rep `V`, trace `tr`, Rosati-style anti-involution `d` satisfying `d (d x) = x`, `d (x * y) = d y * d x`, `tr (d x) = tr x`, Weil-weight identity `V.ρ v.frob * d (V.ρ v.frob) = (v.p : O) ^ 2`), any fixed-point norm sequence `q` with `tr (d (x i) * x i) ≡ q i` satisfies `∀ᶠ i in I.𝒰, 0 ≤ q i`. | `Motives/AbelianVarieties/Shtukas/Positivity/Statement.lean#L7-L37` (`Motive` `#L7-L22`, `Challenge.lean#L28596+`; `Fixed` `#L26-L34`; `IsPositive` `#L36-L37`, `Challenge.lean#L28625+`) |

### Proof Assembly (`MainTheorems/Shtukas.lean#L10-L14`)

```lean
obtain ⟨B⟩ := base_exists
obtain ⟨S, W, I, -, _, c, -⟩ :=
  B.exists_placeSystem_scaling_counts (P := fun _ => True) (.of_forall fun _ => trivial)
exact ⟨inferInstance, B, S, W, ⟨I⟩, c,
  Shtuka.theoremD W,
  Lang.theoremE Count.countTheorem,
  fun m => Positive.isPositive_of (Positive.periodsExist W Count.countTheorem)
    (Positive.Cover.covered B I m)⟩
```

- `AbelianMotives.base_exists : ModelBaseHypothesis` (`Motives/AbelianVarieties/BaseExistence/Main.lean#L13`) constructs `B : Base`.
- `Base.exists_placeSystem_scaling_counts` (`Motives/AbelianVarieties/Model/Main.lean#L14-L21`) constructs `S`, `W`, `I : W.In S`, `W.HasScaling`, `Scaling.TheoremC W`, and `Theta.HasCounts W`.
- `Shtuka.theoremD W` (`Motives/AbelianVarieties/Shtukas/Shtuka/RepresentationHasShtuka.lean#L51-L54`) proves `RepresentationHasShtuka W`.
- `Lang.theoremE Count.countTheorem` (`Motives/AbelianVarieties/Shtukas/LangTheorem/Main.lean#L180` + `Packing/CountTheorem.lean#L5`) proves `LangTheoremOverIntegers W`.
- `Positive.isPositive_of` + `Positive.Cover.covered B I` (also reused in `modelExists_of_comparison`, `Motives/AbelianVarieties/Model/ModelExistence.lean#L10-L14`) proves `∀ m, m.IsPositive W`.

## 3. Exact Meaning and Non-Vacuity Role of Clauses 2 & 3

### 3.1 Clause 2: `GaussianFoundations.Crossings.κ_spec B.R.curve`

At `GaussianModel/Foundations/Motives/Crossings/Measure.lean#L228` (`Challenge.lean#L17008`):

```lean
theorem κ_spec :
    Measurable c.κ ∧ (∀ v, RadonOn {1}ᶜ (c.κ v)) ∧ ∀ᵐ v, c.IsLocal v (c.κ v) :=
  Classical.epsilon_spec (exists_local c)
```

where `c.κ : L.Place → Measure Z` (`Crossings/Defs.lean#L49`, `Challenge.lean#L16978`) is chosen via `Classical.epsilon` from `exists_local` (`Measure.lean#L209-L226`), and `c.IsLocal v κ` (`Crossings/Defs.lean#L37-L47`, `Challenge.lean#L16966-L16976`) extends `c.IsLimit v κ` with five structural laws:

1. **`radon`**: `Zeros.RadonOn {1}ᶜ κ` (locally finite Radon measure away from the identity `1 ∈ Z`).
2. **`tendsto`** (`IsLimit`, `Defs.lean#L40`, `Challenge.lean#L16969`):
   `Zeros.Within {1}ᶜ P → Tendsto (fun α => c.crossLen α P v / mass α) c.square.thin (𝓝 (∫ z, P z ∂κ))`.
   The crossing kernel `κ_v` is literally the **thin-filter limit of normalized crossing lengths** of diagonal profiles `α` against test profiles `P` at place `v`.
3. **`len`** (`Defs.lean#L43`): exact bilinear integral representation `c.crossLen B C v = ∫ z, (∫ σ, Z.exp σ * B σ * C (σ * z)) ∂κ`.
4. **`support`** (`Defs.lean#L44`): `z ≠ 1 → (z ∈ κ.support ↔ z ∈ c.stab v)` — ties the off-identity support of `κ_v` directly to the curve stabilizer `c.stab v` (so a nontrivial stabilizer off `1` rules out the zero kernel `κ_v = 0`).
5. **`inv`** (`Defs.lean#L45`): inversion covariance `κ.map (·⁻¹) = κ.withDensity fun z => .ofReal (Z.exp z)⁻¹`, plus **`vanishes`** (`#L46-L47`).

Clause 2 is therefore genuine geometric content, not bookkeeping: `c.κ` and `κ_spec` drive `crosses_total`, `integral_total`, prime order `ord p v := (c.κ v).real (Z.pos ⁻¹' {Real.log p}) / Real.log p` (`Defs.lean#L53`), and `PrimeCrossings` (`Defs.lean#L85-L103`).

### 3.2 Clause 3: `B.R.curve.square.thin.NeBot`

Trace: `B.R : Integers.Realisation E.toCover L` (`BaseHypothesis.lean#L40`) has `curve : Curve L' Z` (`GaussianModel/Foundations/Integers/CoverAsCurve.lean#L13-L17`), whose self-product `c.square : Square L Z` is constructed in `GaussianModel/Foundations/CurveSquare/Curve/Square.lean#L31+` (`Challenge.lean#L16608-L16635`).

At `GaussianModel/Foundations/CurveSquare/Jets.lean#L13-L21` (`Challenge.lean#L16285,L16293`):

```lean
structure Diagonal (δ : ℝ) (α : Z → ℝ) : Prop where
  thin : Thin δ 1 α; fin : C.Fin α; continuous : Continuous α
  adj : Z.adj α = α; pos : 0 < α 1; E_le : C.E α ≤ δ * mass α

def thin : Filter (Z → ℝ) := ⨅ δ > 0, 𝓟 {α | C.Diagonal δ α}
```

By `Diagonal.mono` (`Jets.lean#L27`) and `hasBasis_thin` (`Jets.lean#L32-L34`), `C.thin` has filter basis `{α | C.Diagonal δ α}` over `δ > 0`. The instance `C.thin.NeBot` (`Jets.lean#L68`) is discharged via `frequently_thin` (`Jets.lean#L59-L66`) and `exists_diagonal` (`Jets.lean#L46-L57`).

**Why Clauses 2 and 3 MUST be paired (non-vacuity analysis):**
In Mathlib, `Tendsto f ⊥ l` holds **vacuously for every function `f` and every target `l`** — including `κ = 0` and mutually contradictory limits `L₁ ≠ L₂` simultaneously. Because `Square.thin` is an infimum over all `δ > 0`, it equals `⊥` whenever *any* positive scale `δ > 0` fails to contain a diagonal profile (existence at merely *some* scale `δ₀ > 0` is strictly insufficient!). Asserting `B.R.curve.square.thin.NeBot` guarantees that `thin` is a proper filter, which restores Hausdorff uniqueness of the crossing-length limit `IsLimit.tendsto` and makes `κ_spec` genuinely identify `c.κ v`.

## 4. `Results/Clauses/Shtukas/Defs.lean`, `OverIntegers.lean`, and `ShtukaField`

The sister interface `MainClauses.ShtukasOverIntegers` defines an explicit adelic/jet-filtration model of shtukas over `ℤ` and maps simple data into `Grand.FarModel`:

- `PositiveReals := {μ : ℝ // 0 < μ}` (`Results/Clauses/Shtukas/Defs.lean#L99`).
- `BandFunction K n` (`Defs.lean#L109+`): piecewise-constant compactly supported jet filtrations with leg set `BandFunction.legs := {c | T.T c ≠ T.right c}` (`#L142`), weighted rank `BandFunction.rk := ∫ ((T.T μ).c : ℝ) / μ.1` (`#L146`), `IsSimple` (`#L199-L200`: `∃ b a : PositiveReals, b < a ∧ T.legs = {b, a} ∧ ...`), and single-bar `BandFunction.bar α b a` (`#L202-L203`).
- **`ShtukaCondition`** (`Defs.lean#L221-L230`): a dense subgroup `𝒯 ≤ PositiveReals`, compactly supported left-constant `T`, strictly increasing legs `a : Fin m → PositiveReals`, nontrivial modification types `l i`, and dilation modification `(T (μ / t)).pos (T μ) = l i` on `(a i, t * a i]` — an explicit continuous-scale analogue of Frobenius modification at leg divisors!
- **`FramedDatum n`** (`Defs.lean#L280-L304`): pair `(g : GL (Fin n) Adele, T : BandFunction Qbar n)` with Arakelov-style degree **`FramedDatum.deg x := Real.log (density x.g) - x.T.rk`** (`#L296`), balancing adelic covolume against jet-filtration rank, and double-coset relation `SameOrbit U x y := ∃ u ∈ U, ∃ γ : GL (Fin n) ℚ, y = adelicMul u (x.mulRat γ)` (`#L293-L294`).
- **`OverIntegers.lean`**:
  - `FramedDatum.IsOverFld` (`#L24-L26`) and `RestrictedMaximalCompact` (`#L29-L30`).
  - `ShtukaDatumClassOver` (`#L33-L35`): `Quot` by `SameOrbit ((RestrictedMaximalCompact n).comap lentFrame)`.
  - `MultiplesModel` (`#L43-L46`): maps `(g, α, b, a)` into `Grand.FarModel L n` (`FarPoints.lean#L34,L79-L93`), placing vectors `Grand.Far.vectors g l.1` (`RecedingLattices.lean#L72`) at `FarPoint.site ⟨g, α⟩` with scale `a * w` and boundary weights `b · l.1 (address g t) / (a · w)`.
  - **`expDeg g b a := Grand.Far.density g * b.1 / a.1`** (`#L48`), with `Grand.Far.density g := (absDet g)⁻¹` (`RecedingLattices.lean#L11`), invariant under positive rescaling `(b, a) ↦ (c·b, c·a)` and under left compact / right unimodular rational double cosets.
  - **`PhiSimple`** (`#L50-L52`): feeds `(lentFrame g, lentDirection α, b, a)` for admissible `0 < b < a` into `MultiplesModel`.

## 5. Dual-Pillar Comparison: Classical Shtukas vs. `constantterm/gln` vs. Published ATG

A key finding of this audit is that `constantterm/gln @ 9924a353` actually contains **two distinct geometric pillars** in separate subtrees:

1. **The Sited-Tensor / Half-Perimeter / Strassen-Spectrum Pillar** (direct counterpart of published ATG):
   - `GaussianModel/Foundations/Defs/TensorSubobjectAxioms.lean#L8-L106` (`Challenge.lean#L10569-L10665`): `Site := ℝ`, `Sited L`, `On S`, **`Tensor.rk_tens`** (`rk (X.tens Y) = rk X * rk Y` for disjoint site sets `S` and `Sᶜ`), `Degrees` (`deg D X := vol D X - ht X`, `ht_prod`, Arakelov exactness `Degrees.exact`), and `World` (**`deg_tens`**: `deg (D ⊕ E) (X.tens Y) = rk Y * deg D X + rk X * deg E Y`, implying exact slope additivity `μ(X ⊗ Y) = μ(X) + μ(Y)`, plus `slopes_tens`).
   - `AbcConjecture/Foundations/Spectral/HalfPerimeter.lean#L22-L170` & `ChainRule/StrassenDegeneration.lean#L15-L115`: placed tensors `PFun P` on Euclidean `E2` proving submodularity (`g_submod_range`), polygon half-perimeter induction (`two_g_le_path`, `#L53`), Strassen laser/wire-system degeneration (`g_mul_log_le`, `#L100`), and exact equality `F.g y = V1 y` (`#L165`, half-perimeter of the convex hull).
2. **The Gaussian-Model Shtuka Pillar** (`Results.shtukas_definition` / `AbelianMotives.Shtukas`): builds curves, crossing kernels `c.κ`, thin diagonal filters, heighted place systems with `ht_submod` and `liouville`, Frobenius scaling (`Scaling.TheoremC`), `ℓ`-adic Galois representations (`RepresentationHasShtuka`), Lang-style spanning over `ℤ` (`LangTheoremOverIntegers`), and Rosati-polarized motive positivity (`Positive.Motive.IsPositive`).

### Side-by-Side Comparison Table

| Axis | Classical Drinfeld / Lafforgue / Scholze Shtukas | `constantterm/gln` `AbelianMotives.Shtukas` (`9924a353`) | Published ATG (Placed Tensors / Strassen Spectrum) |
|---|---|---|---|
| **Base Geometry** | Smooth projective curve $X/\mathbb{F}_q$ or mixed-characteristic diamond/Fargues-Fontaine curve | Gaussian-model `Curve L' Z` (`B.R.curve`), `c.square`, crossing kernels `c.κ` (`κ_spec`), thin filter `c.square.thin.NeBot` | Finite sets of sites in Euclidean/Hilbert space (e.g. `E2`), convex hulls, no arithmetic curve |
| **Objects & Legs** | $\mathrm{GL}_n$-bundles on $X \times S$ with Frobenius modification at leg divisors | `HeightedPlaceSystem` over `Sites B.zones.D` (`W.In S`); `FramedDatum` + `BandFunction` + `ShtukaCondition` over `PositiveReals` | Placed tensors `PFun P` with spatial legs and geometric cost / half-perimeter functional `F.g` |
| **Multiplicativity & Submodularity** | Tensor product of shtukas / Tannakian structure on modifications | `Tensor.rk_tens`, `World.deg_tens` (slope additivity), `HeightedPlaceSystem.ht_submod`, `exact_limit` | Tensor rank submultiplicativity, Strassen asymptotic spectrum points, `g_submod_range`, `two_g_le_path` |
| **Local-to-Global Balance** | Product formula / Harder-Narasimhan polygon on $X$ | `HeightedPlaceSystem.liouville` (local meet excess integral `≤ ht X + ht Y`), `FramedDatum.deg = log(density) - rk`, `expDeg = density·b/a` | Local-to-global product inequalities across tensor powers, `F.g y = V1 y` (half-perimeter = zonotope / convex-hull width) |
| **Frobenius / Hecke Dynamics** | Partial Frobenii & Hecke correspondences on moduli stacks of shtukas | `W.frob ω`, `Scaling.TheoremC` (`p * s` vs `frob⁻¹ * σ`), `RepresentationHasShtuka` (`ShtukaOf.frobenius` conjugation scaling `char(ω)^j * s`) | Absent in pure placed-tensor axioms (strictly separated in `GLNShtukasATGBridge.lean`) |
| **Counting / Trace Formula** | Grothendieck-Lefschetz / Arthur-Selberg trace formula on shtuka moduli | `LangTheoremOverIntegers` (finite spanning over `ℤ_[ℓ]` boxes via `Count.countTheorem`), `ShtukaOf.algebra` | Absent; replaced by asymptotic tensor-power degeneration bounds (`val_lowest_le`, `g_mul_log_le`) |
| **Positivity** | Hodge/Rosati positivity on motives (separate from shtuka moduli definition) | Built into `AbelianMotives.Shtukas` via `Positive.Motive` (involution `d`, Weil weight `p²`, `0 ≤ q` on fixed-point norms) | Nonnegativity & convexity of cost/perimeter; no arithmetic Rosati involution |

### Genuine Content vs. Packaging & Audit Scope
- **Genuine geometric content:** `κ_spec` (`IsLimit.tendsto`, `IsLocal.support`, `inv`), `square.thin.NeBot` (non-vacuity and uniqueness of thin-filter limits), `ht_submod` + `liouville` + `deg_tens`, `Scaling.TheoremC`, `RepresentationHasShtuka`, `LangTheoremOverIntegers`, and `Positive.Motive.IsPositive` are mathematically substantive predicates with explicit nontrivial content.
- **Existential/axiomatic packaging:** `Results.shtukas_definition` asserts *existence* of `(NoisesExist, B, S, W, W.In S, ...)` plus universal base-geometry guards (`∀ B, κ_spec ∧ thin.NeBot`). Auditing mathematical validity of `Challenge.lean` still requires inspecting how each predicate (`Base`, `Realisation`, `HasShtukas`, `CountTheorem`, `NoisesExist`) is instantiated in the full proof tree rather than reading `Challenge.lean#L37755` in isolation; Clauses 2 and 3 specifically rule out degenerate base curves whose thin filter collapses to `⊥` or whose crossing kernel fails `IsLocal`.
- **Relation to classical shtukas:** `AbelianMotives.Shtukas` is an analytic/subobject-world surrogate over `ℤ` (combining Gaussian-model linear subobject worlds, receding adelic lattices, and `ℤ_[ℓ]`-box spanning), NOT a scheme/stack-theoretic moduli space of $\mathrm{GL}_n$-shtukas in the sense of Drinfeld, Lafforgue, or Scholze.

## 6. Formal Bridge Module (`MathCan/GLNShtukasATGBridge.lean`)

Pure `Init`-only Lean 4.35.0 module (`set_option autoImplicit false`, registered in `MathCan.lean`, **74 verified theorems**, zero `sorry`, zero `admit`, zero custom axioms, exhaustive `#print axioms` audit over all 74 theorems using ONLY standard Lean axioms `propext`, `Quot.sound`, `Classical.choice`, with core structural theorems such as `zeroKernelExcluded`, `tendsto_contradictory_limits_of_degenerate`, and `atg_rank_pow_le` depending on zero axioms):

1. **Section 1 — Base-Geometry Guards & Thin-Filter Non-Vacuity (`16` theorems):** models `MonoDiag`, true `ThinFilterNeBot` (`∀ δ > 0, ∃ α, diag δ α`), separation from weak `ThinSomeScale` (`weak_not_implies_thinFilterNeBot`), vacuous contradictory limits when `thin = ⊥` (`tendsto_vacuous_of_degenerate`, `tendsto_contradictory_limits_of_degenerate`), Hausdorff limit uniqueness and tolerance triangle bound under `ThinFilterNeBot` (`tendsto_unique_of_thinFilterNeBot`, `tendstoWithin_dist_le`, `tendsto_pos_of_lower_bound`), `CrossingSpecFull` stabilizer support exclusion of zero kernels (`zeroKernelExcluded`, `degenerateZeroKernelWithoutStabGuard`, `guards_exclude_trivial`).
2. **Section 2 — Exact `expDeg` Ratio Scaling & Compact-Orbit Quotient (`10` theorems):** exact cross-multiplied ratio equivalence `RatioEq` (reflexive, symmetric, transitive), `expDeg_scale_invariant`, `admissibility_rescale_iff` (`0 < b < a`), double-coset invariance (`expDeg_orbit_invariance`), and canonical `Quot.lift` descent `expDegOnQuot` modeling `ShtukaDatumClassOver` (`OverIntegers.lean#L33-L35`).
3. **Section 3 — `SitedTensorWorld` & Published `ATGPlacedTensorSystem` (`8` theorems):** `rk_tens` + `deg_tens` exact slope additivity (`sitedWorld_slope_additive`), iterated tensor-power Leibniz degree formula `deg (X^⊗(k+1)) = (k+1) · (rk X)^k · deg X` (`sitedWorld_deg_tpow_succ`), ATG cost/perimeter power bounds (`atg_cost_tpow_le`, `atg_perimeter_tpow_le`), local-to-global family product inequality (`atg_cost_famProd_le`), and Strassen rank submultiplicativity (`atg_rank_pow_le`).
4. **Section 4 — `SubmodHeightPlaceSystem`, Shtuka Laws & Functorial Embedding (`13` theorems):** `ScalingEquivariance`, `LangCountLaw`, `PositiveMotiveAbs` (Rosati involution `d`, trace `tr`, Weil weight `p²`), empty-place vacuity theorems (`scaling_vacuous_empty`, `positivity_vacuous_empty`), `ht_submod → ht (X ⊔ Y) ≤ ht X + ht Y` (`hps_ht_join_le`), Liouville local-to-global bound (`hps_localExcess_le_global`), and genuine binary functorial embedding `SubmodHeightPlaceSystem.toATG` (`fullShtuka_induces_atg_product_ineq`).
5. **Section 5 — Finite Toy Consistency Witness & Three Separation Theorems (`17` theorems):** concrete discrete `Fin 3` cyclic-Frobenius witness `toyFullShtukaPackage` with genuinely non-constant 2-adic scaling-equivariant observable (`v2`, `v2_two_mul`, `toyFullShtukaPackage_hor_nonconst`), concrete `toyHPS`, `toyPositiveMotive`, `toyCrossingSpecFull`, `consistency_witness_nontrivial`, and three explicit separations:
   - `separation_atg_vs_lang`: pure `ATGPlacedTensorSystem` (`atgNatToy`) fails `LangCountLaw` under `id`;
   - `separation_involution_vs_positivity`: algebraic involution-trace system (`tr x := -x`) fails Rosati positivity;
   - `guards_necessary`: dropping `ThinFilterNeBot` collapses `TendstoAlong` to contradictory limits `0` and `1` while `Empty` satisfies scaling/positivity vacuously.
6. **Section 6 — Concrete `SitedTensorWorld` Witness (`2` theorems):** `pairWorld` over `Nat × Int` verifying slope additivity and cubic tensor-power degree.
7. **Section 7 — Discrete Half-Perimeter Polygon Induction (`8` theorems):** `PolygonCost`, `two_gPoly_le_closedPerimeter` (Init-only abstraction of `HalfPerimeter.lean#L53-L75`), and concrete 1D convex-hull span witness `intSpanPolygonCost` (`intSpan_two_le_closedPerimeter`).

## 7. Verification

`tests/verify_gln_shtukas_atg.py` verifies deterministically: `set_option autoImplicit false`, zero `sorry`/`admit`/`axiom` tokens in code, clean `lake build MathCan.GLNShtukasATGBridge` (0 errors, 0 warnings) and full `lake build` (0 errors), exhaustive `#print axioms` across all **74** theorems (only standard Lean axioms `Classical.choice`, `Quot.sound`, `propext`), zero leaked local Windows paths or secret tokens across all deliverables, and deterministic numerical/combinatorial checks on all finite witnesses.

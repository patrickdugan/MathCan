# Pure Mathematical Extrapolations of `constantterm/gln` into `MathCan` (`Init`-Only Lean 4.35.0)

## Overview

This research track distills four core structural engines from `constantterm/gln` into self-contained, zero-Mathlib (`import Init`) Lean 4.35.0 modules inside `patrickdugan/MathCan`, together with explicit finite non-vacuous model witnesses and an automated deterministic verification suite (`tests/verify_gln_extrapolations.py`).

- **Toolchain:** `leanprover/lean4:v4.35.0` (`Lean 4.35.0`, `Lake 5.0.0`)
- **Axiom Hygiene:** Zero `sorry`, zero `admit`, zero `axiom` declarations, zero `Mathlib` imports. All 70 `#print axioms` receipts across the 4 modules depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, or none).
- **Totals:** **161 verified theorems** across 4 modules (3,064 lines of Lean 4) + 14 deterministic Python verification tests covering static hygiene, live `lake build` `#print axioms` receipts, and exhaustive/seeded cross-checks of every mathematical witness.

---

## Module-by-Module Correspondence & Verified Results

| `MathCan` Module | Theorems | `#print axioms` | `constantterm/gln` Source Anchor(s) | Concrete Non-Vacuous Witness |
| --- | ---: | ---: | --- | --- |
| `MathCan/GLNTensorSlopes.lean` | 41 | 17 | `GaussianModel/Foundations/Defs/TensorSubobjectAxioms.lean`, `GaussianModel/Foundations/Assembly/HypothesisComparison.lean` | `finSubWorld n` (Boolean subsets `Fin n → Bool`, unconditional `fin_slopes_tens_add`), `cyclicShift3Rel` (`IsPacking`) |
| `MathCan/GLNCodesWeilBridge.lean` | 50 | 18 | `GaussianModel/Foundations/Defs/Code.lean`, `GaussianModel/Foundations/RiemannHypothesisAndCodes.lean`, `GaussianModel/Foundations/Assembly/CriticalLine.lean`, plus `MathCan/RHMainLogic.lean` | `GaussInt.cyclotomic4` (`Z[i]` for `N = 4`, exact `parseval_Z4`), `toy_lipschitz_not_faithful`, `toy_faithful_not_lipschitz` |
| `MathCan/GLNGatesAndSwaps.lean` | 36 | 15 | `GaussianModel/Foundations/ChargedBits/Defs.lean`, `GaussianModel/Foundations/Assembly/GatesAndCharges.lean`, `GaussianModel/Foundations/ChargedBits/ChargeProjections.lean`, `GaussianModel/Foundations/ChargedBits/Automorphisms.lean`, `GaussianModel/Foundations/Defs/FactorExchange.lean` | `cnot4`, `toffoli4`, `swap23` on `Fin 4 → Bool`, disjoint commutation `cnot4_swap23_comm`, conjugation `cnot4_conj_swap12_isGate` |
| `MathCan/GLNAsymptoticPreorder.lean` | 34 | 20 | `ForMathlib/AsymptoticSpectrum/Tensor/Classes.lean`, `Image.lean`, `Mass.lean`, `Scalars.lean` | `natPairMonoid` + `fstSpectralPoint` (`natPair_spectral_separation`), `fin3WireMonoid`, `intHeightRing` (`intHeightRing_dot_witness`) |
| **Total** | **161** | **70** | **13 source files across `GaussianModel/Foundations` and `ForMathlib/AsymptoticSpectrum`** | **9 explicit finite witnesses** |

---

### 1. `MathCan/GLNTensorSlopes.lean` — Arakelov Degrees, Rational Slopes & Tensor Slope Additivity

**Source grounding (`constantterm/gln`):**
- `GaussianModel/Foundations/Defs/TensorSubobjectAxioms.lean`: `Divisors`, `Degrees` (`rk`, `vol`, `ht`, `exact`), `deg := vol - ht`, `SlopesLe`, `distAt`, `IsPacking`, `World.deg_tens`, `World.slopes_tens`.
- `GaussianModel/Foundations/Assembly/HypothesisComparison.lean`: rank-distance identity `dist X A = 2 * rk (X ⊔ A) - rk X - rk A` and anchor submodularity `dist (X ⊔ Y) A + dist (X ⊓ Y) A ≤ dist X A + dist Y A`.

**Key extrapolated results:**
- Exact cross-multiplied rational slopes `Slope := (num : Int, den : Nat, 0 < den)` with transitive order `Slope.le_trans` and exact addition `Slope.add` (no real-number approximation).
- `DegreeWorld` with modular `rk`, submodular `ht`, modular/shift-equivariant `vol`, derived `deg := vol - ht`:
  - `DegreeWorld.deg_sup_add_inf_ge`: Harder–Narasimhan supermodularity `deg D X + deg D Y ≤ deg D (X ⊔ Y) + deg D (X ⊓ Y)`.
  - `DegreeWorld.deg_exact`: exact-sequence degree subadditivity (`deg D X ≤ deg D kerX + deg E imX`).
  - `DegreeWorld.slopesLe_mono_slope`, `DegreeWorld.slopesLe_subinterval`, `DegreeWorld.slopesLe_shift_divisor` (divisor shift by `E` shifts all maximal slopes by `ddeg E`).
  - `DegreeWorld.distRk_symm`, `distRk_self`, `distRk_eq_sup_sub_inf`, `distRk_nonneg`, `distRk_triangle`, `distRk_submodular_anchor`, and weighted `distAt_symm`, `distAt_self`, `distAt_triangle`, `distAt_congruence_bound`.
- `DirectProductBridge` (`deg_prod`) and `TensorProductBridge`:
  - Exact gap factorizations `rk_tens_diff_identity` (`(rk X - rk X') * (rk Y - rk Y')`) and `deg_tens_diff_identity` (`(rk Y - rk Y')*(deg X - deg X') + (rk X - rk X')*(deg Y - deg Y')`).
  - `slopes_tens_add`: exact rational tensor-product top-quotient maximal-slope additivity (`a + b`).
- `IsPacking` (`isPacking_unique_correspondence`) and concrete packing witness `cyclicShift3_isPacking` on `Fin 3`.
- **Concrete finite witness `finSubWorld n`**: satisfies all `DegreeWorld` axioms and proves **unconditional** full intermediate-subobject tensor-slope additivity `fin_slopes_tens_add` for *every* `Z` with `X' ⊗ Y ⊔ X ⊗ Y' ≤ Z ≤ X ⊗ Y`.

---

### 2. `MathCan/GLNCodesWeilBridge.lean` — RHD-03 vs. GLN Codes Route, Critical-Line Collapse & Discrete Parseval

**Source grounding (`constantterm/gln` & `MathCan`):**
- `GaussianModel/Foundations/Defs/Code.lean`: `Primes`, `PrimeDivisors`, `Code`, `Code.Lipschitz`, `Code.Faithful`, `Primes.Weil`, `Primes.WeilInequality`, `CodesGiveWeil`.
- `GaussianModel/Foundations/RiemannHypothesisAndCodes.lean`: `Main.riemann`, `Main.hecke`, `Main.hecke_line`, `Main.same_codes`.
- `GaussianModel/Foundations/Assembly/CriticalLine.lean`: `Hecke.IsXi.re_eq` (nonvanishing on `Re s > 1/2` + `1 - conj s` reflection symmetry forces `Re s = 1/2`).
- `MathCan/RHMainLogic.lean`: `OpenLiteratureProxy`, `open_literature_is_row_and_recT`, `final_rh_route_from_supplied_mathematical_bridges`.

**Key extrapolated results:**
- **Propositional route comparison (`gln_codes_route_implies_critical_line`, `gln_interface_equiv_conj`, `rhd03_to_gln_route_bridge`):** contrasts RHD-03's 2-component collapsed interface (`Row ∧ RecTExists`) with `constantterm/gln`'s 5-component factored interface (`HasWorld ∧ HasCode ∧ CodeLipschitz ∧ CodeFaithful ∧ CodesGiveWeilHyp`), plus finite logical-independence witnesses `toy_lipschitz_not_faithful` (`A(z) = 0`) and `toy_faithful_not_lipschitz` (`A(z) = z^2`).
- **Exact critical-line symmetry collapse:** `critical_line_symmetry_collapse_int`, `critical_line_symmetry_collapse_rat`, and `isXi_re_eq_exact` (exact algebraic core of `IsXi.re_eq` on `ComplexRatCoord` under `s ↦ (1 - re, im)`).
- **Exact Lagrange identity & Cauchy–Schwarz square-root cancellation:** `lagrange_identity` (`(∑ a_i^2)(∑ b_i^2) - (∑ a_i b_i)^2 = ∑_{i < j} (a_i b_j - a_j b_i)^2`), `cauchy_schwarz_list`, and `sq_sum_le_length_mul_sum_sq` (`(∑ a_i)^2 ≤ N * ∑ a_i^2`).
- **Exact character orthogonality & Parseval on `Z / N Z`:** `CyclotomicRing.geomSum_telescope`, `CyclotomicRing.char_orthogonality`, concrete Gaussian-integer witness `GaussInt.cyclotomic4` (`ω = i` in `Z[i]`), and exact `GaussInt.parseval_Z4` (`∑_{k<4} |f̂(k)|^2 = 4 * ∑_{x<4} f(x)^2`).
- **Discrete finite-flow Weil positivity & prime-code stability:** `weilQuad_zero`, `weilQuad_sum_eq_sq`, `weilQuad_sum_nonneg` (`∑_g ∑_x ψ(x) ψ(x+g) = (∑_x ψ(x))^2 ≥ 0`), `weilQuad_cauchy_schwarz_bound` (`weilQuad(g)^2 ≤ weilQuad(0)^2`), `prime_code_congruence_iter`, and `prime_code_multi_shift_bound`.

---

### 3. `MathCan/GLNGatesAndSwaps.lean` — Local Bit-Gates, Disjoint Commutation & Swap-Decomposition Equivariance

**Source grounding (`constantterm/gln`):**
- `GaussianModel/Foundations/ChargedBits/Defs.lean`: `IsGate` (`writes`, `reads`).
- `GaussianModel/Foundations/Assembly/GatesAndCharges.lean`: `isGate_inv`, `Action.perm_graph`.
- `GaussianModel/Foundations/ChargedBits/ChargeProjections.lean`: `isGate_mono`, `isGate_mul`, `mul_comm_of_isGate_of_disjoint`, `bits`, `isGate_bits`, `isGate_conj_bits`.
- `GaussianModel/Foundations/ChargedBits/Automorphisms.lean`: `exists_swaps`.
- `GaussianModel/Foundations/Defs/FactorExchange.lean`: `Class.HasSwaps`.

**Key extrapolated results:**
- Self-contained `Init` permutation group `Perm α` with `id`, `symm`, `comp`, `swap`, and full group laws.
- Local gate algebra on `Site → Bool`: `isGate_id`, `isGate_mono`, `isGate_inv` (exact piecewise splicing proof), `isGate_comp`, `isGate_disjoint_comm` (disjointly supported gates commute), `bits` group homomorphism, `isGate_bits`, and `isGate_conj_perm` (site conjugation maps support `I` to `I.map g.toFun`).
- `exists_swaps` (finite-support transposition decomposition) and `swap_decomp_equivariance` (any support-respecting action that is equivariant on single transpositions `Perm.swap a b` is equivariant on *every* site permutation `g : Perm Site`), plus `AbstractHasSwaps` / `hasSwaps_of_bits`.
- **Concrete finite-site witnesses on `Fin 4 → Bool`:** `cnot4` (`[0, 1]`), `toffoli4` (`[0, 1, 2]`), `swap23` (`[2, 3]`), proved involutions and gates, with `cnot4_swap23_comm` (disjoint commutation) and `cnot4_conj_swap12_isGate` (conjugation support shift `[0, 1] → [0, 2]`).

---

### 4. `MathCan/GLNAsymptoticPreorder.lean` — Strassen Asymptotic Preorder, Wire Routing & Multiplicative Mass Cones

**Source grounding (`constantterm/gln`):**
- `ForMathlib/AsymptoticSpectrum/Tensor/Classes.lean`: `WeightedSamples`, `Classes`, `IsOrderedAddMonoid`, `boolEdgeWire`, `wire_le_wire_add_wire`, `exists_push_le_push_add_sum_boolEdgeWire`.
- `ForMathlib/AsymptoticSpectrum/Tensor/Image.lean`: `IsSimulatedBy`.
- `ForMathlib/AsymptoticSpectrum/Tensor/Scalars.lean`: `ValuedDomainWithHeight`.
- `ForMathlib/AsymptoticSpectrum/Tensor/Mass.lean`: `LogMassLE`, `LogMassLE.kron`, `Classes.logMassBounds`, `LogMassLE.height_dotProduct_le`.

**Key extrapolated results:**
- `PreorderedAddCommMonoid` with `nsmul`, `Sublinear` exact `Nat`-valued `o(n)` slack (`sublinear_zero`, `sublinear_add`, `sublinear_scale_arg`), and `AsympLe` (`asympLe_of_le`, `asympLe_refl`, `asympLe_trans`, `asympLe_add`, `asympLe_nsmul`).
- `SpectralPoint` (monotone additive functionals `φ : M → Nat`):
  - `spectral_soundness`: `AsympLe M u a b → φ(a) ≤ φ(b)`.
  - `not_asympLe_of_spectral_witness`: any spectral witness `φ(b) < φ(a)` refutes `AsympLe M u a b`.
  - Concrete separation witness `natPair_spectral_separation`: `¬ AsympLe natPairMonoid (1, 1) (3, 1) (2, 5)`.
- `WireMonoid`: triangle inequality `wire_le_add`, multi-hop path induction `wire_le_path`, `nsmul_wire_le_path`, multi-site `push_relocation_bound`, and concrete Manhattan witness `fin3WireMonoid`.
- `HeightRing` & multiplicative `MassLE` / `MassCone`: `totalMass_kron_le`, `mass_mul`, `mass_pow`, `massCone_zero`, `massCone_add`, `dot_bound` (height of any filtered Kronecker contraction is `≤ B₁ * B₂`), and concrete `Int` witness `intHeightRing_dot_witness` (`≤ 25`).

---

## Axiom Audit Summary (`#print axioms`)

Every `#print axioms` declaration across all four modules was verified via `lake build`:
- `MathCan/GLNTensorSlopes.lean`: 17 receipts — strictly subset of `{propext, Classical.choice, Quot.sound}` (2 axiom-free, 14 `{propext, Quot.sound}`, 1 `{propext, Classical.choice, Quot.sound}`).
- `MathCan/GLNCodesWeilBridge.lean`: 18 receipts — strictly subset of `{propext, Classical.choice, Quot.sound}` (3 axiom-free, 11 `{propext, Quot.sound}`, 4 `{propext, Classical.choice, Quot.sound}`).
- `MathCan/GLNGatesAndSwaps.lean`: 15 receipts — strictly subset of `{propext, Classical.choice, Quot.sound}` (2 axiom-free, 2 `{propext}`, 1 `{Quot.sound}`, 6 `{propext, Quot.sound}`, 4 `{propext, Classical.choice, Quot.sound}`).
- `MathCan/GLNAsymptoticPreorder.lean`: 20 receipts — strictly subset of `{propext, Quot.sound}` (ZERO `Classical.choice`: 3 axiom-free, 4 `{propext}`, 13 `{propext, Quot.sound}`).

---

## Scope & Limitations (Honest Boundary Statement)

1. These four modules isolate and formalize the **exact algebraic, combinatorial, order-theoretic, and propositional skeletons** of `constantterm/gln`'s architecture in pure `Init`-only Lean 4.35.0.
2. They do **not** claim to prove the Riemann Hypothesis, Hecke/automorphic L-function analytic continuation, or adelic Haar-measure convergence in `Init`; rather, `GLNCodesWeilBridge` makes the exact conditional hypotheses explicit (mirroring `MathCan.RHMainLogic`'s dependency-hygiene methodology) while proving the self-contained algebraic core (`isXi_re_eq_exact`, Lagrange/Cauchy–Schwarz, finite-group character orthogonality & Parseval, discrete Weil positivity) unconditionally.
3. In `GLNTensorSlopes`, abstract `slopes_tens_add` covers the exact top tensor quotient `(X ⊗ Y) / (X' ⊗ Y ⊔ X ⊗ Y')` for arbitrary `TensorProductBridge` worlds, while full intermediate-subobject `SlopesLe` additivity is proved unconditionally for the concrete split finite witness `finSubWorld` (`fin_slopes_tens_add`).
4. In `GLNAsymptoticPreorder`, `SpectralPoint` proves the soundness/separation direction of Strassen's asymptotic spectrum theorem constructively in `Init`; the full Hahn–Banach / Zorn converse (existence of a separating spectral point for every non-comparable pair) requires transfinite choice / real-valued semiring duality beyond `Init`.

# GLN-ECC-ASSURANCE-01: arithmetic structure versus computational hardness

Defensive assurance audit of the pinned GLN-ATG comparison
(`research/gln_shtukas_atg/REPORT.md @ 97255388ffa395b0b97166aaab4f7eb5a5ea12f1`).
Question: which conclusions concern elliptic-curve structure, which (if any) establish
computational-complexity statements relevant to ECDSA security, and do any of them change the
case for post-quantum (PQ) migration? Zero cryptanalytic content: no private-key recovery, no
cryptanalytic algorithm design, no unpublished-technique recovery, no speculative attribution.

## 1. Conclusion census of the pinned report

| # | conclusion (pinned report section) | kind | characteristic | ECDSA-relevant complexity? |
|---|---|---|---|---|
| 1 | `Results.shtukas_definition` 3 conjuncts unpacked (S1-S3) | existence package + universal guards | mixed: ℤ_[ℓ]/ℚ_[ℓ] char-0 modules, primes/places finite-field side | none stated |
| 2 | `AbelianMotives.Shtukas` ∃ NoisesExist, B, S, W, In, TheoremC, RepresentationHasShtuka, LangOverIntegers, Positivity | existence theorem (∃-package) | char-0 Galois reps over number fields; finite places via char ω = p | none: no algorithm, no bound, no reduction |
| 3 | proof chain base_exists / exists_placeSystem_scaling_counts / theoremD / theoremE / countTheorem / isPositive_of | existence witnesses (some nonconstructive: Classical.epsilon for κ) | mixed | none |
| 4 | `Crossings.κ_spec`: Measurable κ, RadonOn {1}ᶜ, IsLocal a.e. with support↔stab, inv law | structural kernel existence | measure-theoretic on abstract curve, char-0 local fields context | none |
| 5 | `square.thin.NeBot` thin-filter non-degeneracy instance | structural non-vacuity guard | abstract filter | none |
| 6 | FramedDatum/ShtukaDatumClassOver/MultiplesModel/expDeg/PhiSimple formulas | effective constructions (explicit formulas, Quot) | adelic/ℚ algebraic | none: algebraic identities only (`expDeg = density·b/a` invariance is an identity, not a complexity bound) |
| 7 | side-by-side table classical shtukas vs gln vs ATG | comparative taxonomy | bibliographic | none |
| 8 | bridge module 37 theorems (guards, vacuity, expDeg invariance, ATG cost bounds, toy witnesses) | formal structural math | Init-only abstract | cost bounds `k·cost t + 1`, `rank_pow_le` are structural inequalities over abstract legs, NOT computational complexity of any ECDSA-relevant primitive |
| 9 | verification receipts | process | - | - |

Elliptic-curve-structural content that touches EC-adjacent structure (not ECDSA hardness):
`Positive.Motive.traces` bound `|tr (V.ρ v.frob)| ≤ C·v.p` and `V.ρ v.frob * d (V.ρ v.frob) = (v.p : O)^2`
resemble Frobenius trace/norm relations of abelian varieties (elliptic curves included) but are
stated for abstract `GalRep ℤ_[2] O` motives; `RepresentationHasShtuka` covers ℓ-adic Galois reps
of number fields (EC Galois reps are an instance class, not isolated); `LangTheoremOverIntegers`
produces spanning tuples in ℤ_[ℓ] boxes (Tate-module-lattice-adjacent structure, existence only).

**No conclusion in the pinned report or bridge module states, implies, or bounds any
computational complexity relevant to ECDSA security.** There is no discrete-logarithm statement,
no query bound, no Landau bound on any ECDLP solver, no reduction to/from ECDSA, no
quantum-algorithm statement. The only inequalities are structural (cost subadditivity,
`k·cost t + 1`, rank multiplicativity) over abstract legs with no cryptographic primitive attached.

## 2. Characteristic-zero vs finite-field vs existence vs effective

- Characteristic-zero results: Frobenii over `GalQ`, `ℤ_[2]`/`ℚ_[2]` motive algebra,
  `NumberFieldGaloisGroup K` reps, `ℤ_[ℓ]` boxes, `LangTheoremOverIntegers` over ℤ. These are
  the bulk of `AbelianMotives.Shtukas`.
- Finite-field results: places with `char ω = p`, `ResidueFieldSize u` in the
  `SmallTrace ≤ C·(ResidueFieldSize u)^θ` hypothesis, prime counting in `Count.countTheorem`,
  the finite toy witness (`Fin 3`-style discrete places, cyclic Frobenius). These are structural
  counting/existence statements over finite residue fields, not point-counting complexity bounds
  for EC groups.
- Existence theorems: `AbelianMotives.Shtukas` (∃-package), `exists_local`/`κ_spec` via
  `Classical.epsilon` (nonconstructive selection), `base_exists`, guards existence. None is an
  effective algorithm; several witnesses are nonconstructive.
- Effective constructions: `MultiplesModel`, `PhiSimple`, `expDeg`, `FramedDatum.simple`,
  `BandFunction.bar`, toy witnesses are explicit closed-form constructions (effective in the
  definition sense) with no complexity analysis attached.

## 3. Assumptions audited

Bridge-module assumptions are structure fields: `MonoDiag` monotonicity, `CrossingSpecFull`
(stabOffOne/suppZero/support↔stab), `HPSAbs.ht_frob_le/ht_iter_bound/frob_cycle`,
`OrbitData.density_mul/unitOnU/rationalDetOne`, `ATGPlacedTensorSystem.cost_subadd/
cost_tpow_bound`. Each result inherits its assumptions; dropping them admits degenerate witnesses
(proved in-module: `degenerateZeroKernelWithoutStabGuard`, vacuous-empty witnesses). The pinned
report's §0 epistemic boundary (no identity with any withheld definition; zero cryptanalytic
content) is itself an assumption of this audit and is preserved.

## 4. Formalized implication boundaries (Lean, Init-only)

Module `MathCan/GLNECCAssurance.lean` (clean `lake env lean`, zero sorry/admit/custom axioms):

- abstract group `AGrp` with scalar multiplication; concrete smooth cyclic countermodel `c6Grp`
  (order 6) with machine-checked group laws;
- `HardSmall` small-log countermodel predicate; `c6SmallDLWitness : ∃ k ≤ 5, smul k P = Q`;
- `boundary_structure_not_hardness : ¬ (LangCountLaw toyFrob → HardSmall c6Grp P Q)` --
  checked counterexample: the structural shtuka/Lang law holds in the toy world while a small
  discrete log exists, so structural results do not imply hardness;
- `boundary_hardness_not_structure : ¬ (True → ThinFilterNeBot false-family)` -- hardness-type
  truth does not imply the base-geometry guards (degenerate thin filter witness);
- `boundary_published_generic_bound_independent` carries the published generic sqrt-order bound
  (Pollard-rho-style, bibliographic) as a hypothesis only and exhibits the same structural +
  small-log world, showing published generic bounds do not transfer hardness from structure;
- `boundary_published_smooth_not_structure` carries the published smooth-order decomposition
  result (Pohlig-Hellman-style, bibliographic) as hypothesis only.

Checked counterexamples to unjustified implications: (i) structure ⇒ hardness fails (smooth C6
with small log under full structural axioms); (ii) hardness ⇒ structure fails (degenerate thin
filter under fiat hardness); (iii) published generic bound ⇒ structure fails (same degenerate
witness); (iv) probe coherence ≠ causality is preserved as a non-equation (no theorem equates
them; labels require measured receipts per BEHOLDER contract).

## 5. What remains unproved

- Any ECDLP/EC security implication of the shtuka package: unproved and, per the countermodels
  above, not derivable from the published structural results alone.
- Effective (constructive, complexity-bounded) versions of `κ_spec`/`exists_local` selections:
  the epsilon witnesses are nonconstructive; no extraction complexity is given.
- Complexity of `Count.countTheorem`-style spanning extraction over ℤ_[ℓ]: existence only.
- Whether EC Galois reps arising from curves satisfy `Positive.Motive` hypotheses in the pinned
  repo's sense: not instantiated for any specific curve family in the pinned comparison.
- Quantum speedup or slowdown for ECDLP from the GLN transport work: nothing published in the
  pinned sources addresses it; any such claim would need separate published evidence.

## 6. Defensive assessment: does this change the case for PQ migration?

No. The pinned results are pure arithmetic-geometry structure (existence packages, guards,
algebraic identities, structural inequalities). They contain zero ECDLP complexity statements,
zero quantum-algorithm statements, and zero cryptanalytic content; the checked countermodels show
structural truth is compatible with both easy and hard discrete-log worlds, so no security
conclusion (positive or negative) transfers from them to ECDSA. The PQ-migration case rests on
published quantum algorithms (Shor-style, bibliographic) and standards timelines, which these
results neither strengthen nor weaken. Defensive posture unchanged: keep PQ migration on its
existing published-risk basis; treat the GLN-ATG comparison as mathematics-only; do not cite it
as ECDSA security evidence in either direction; preserve negative findings (no complexity
implication found) rather than inferring safety or danger.

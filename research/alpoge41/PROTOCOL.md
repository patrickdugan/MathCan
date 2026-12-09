# ALPOGE-41: frontier statement audit and prerequisite gym

Registered 2026-12-08; status: INVENTORY_HARNESS_TESTED_SYNTHETIC / REAL_SOURCE_BLOCKED.

## Sources and evidence

- User-selected mirror: https://huggingface.co/datasets/nielsr/alpoge-lean-statements (revision and license not verified in this run).
- Original: https://alpo.ge/statements_only.tar.gz
- December 7 draft 0.5 index and mathematical commentary: https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/
- The commentary reports 41 Lean files, 69,913 archive bytes, and SHA-256 prefix 8320c39d8c43ba74. Full digest and file hashes remain unknown. The archive contains conjectural statements with placeholder proofs.
- MathCan base: 8664c6bac3ddbd96582542653f3833b3477f8422 (Lean v4.35.0; no Mathlib dependency).
- No source files are vendored, and no redistribution permission is assumed. Keep originals and raw diagnostics in a private local workspace until rights are established.

## Phase A: acquisition and isolated replay

1. Read applicable AGENTS.md files. Root, research/, and research/alpoge41/ AGENTS.md were absent at registration.
2. Acquire the original archive in a disposable, unprivileged environment. Independently record the full digest; the prefix is only a corroborating fingerprint. Record the HF dataset revision separately and compare per-file hashes if available. If the registered archive size/prefix differs, freeze a new revision and record the discrepancy before proceeding.
3. Run `python research/alpoge41/audit.py --self-test`. Then use `python research/alpoge41/audit.py --archive /private/statements_only.tar.gz --sha256 FULL_DIGEST --out /private/inventory.json`. Commit only the hash inventory and shareable receipts.
4. Manually inspect every source for executable commands, imports, trust bypasses and placeholder declarations before any Lean execution. Use a disposable environment with no credentials, no network during replay, and bounded CPU/RAM/time. Create a separate Mathlib workspace, pin the compatible Lean version and full Mathlib commit, and retain the Lake manifest. Do not change the root MathCan toolchain.
5. Rerun the inventory command with `--compile-reviewed --workspace /private/mathlib-workspace --mathlib-commit FULL_COMMIT`. Preserve failures, timeouts, diagnostics in the private workspace (the harness currently records diagnostic hashes and exit codes). Record exact compiler commands and tool versions. Independently replay a sample of successful statements.
6. A successful elaboration only establishes that Lean accepts the file. Independently verify that each intended Statement has type Prop, identify the precise theorem and placeholder(s), inspect assumptions and print axioms when appropriate. No solved-proof credit is possible for the supplied sorry placeholders.

## Phase B: semantic audit (all 41 rows)

Each row must contain source hash, family, exact declaration, natural-language mathematical target, standard reference, quantifier ordering, side conditions, normalization, custom definitions, comparison lemma or counterexample, reviewer and disposition. Labels: UNREVIEWED, MATCHES_REFERENCE, STRONGER_CLAIM, WEAKER_CLAIM, AMBIGUOUS, VACUOUS_OR_WRONG. Require independent review before closing a semantic issue.

Prioritize custom genus and height constructions, local reduction/conductor definitions, and special subvarieties. Check nonempty domains, positivity, denominators and boundary conditions. Use small counterexamples and known special cases as probes; a bounded check cannot prove the conjecture.

## Phase C: dependency graph

Use distinct edge kinds: candidate mathematical implication, verified Lean implication, definition equivalence, or shared prerequisite. Every edge begins UNVERIFIED until a checked proof or authoritative reference is attached. Never import a supplied theorem with sorry as a trusted proof.

Seed candidate work:
- Artin holomorphy plus Dedekind zeta factorization: analytic zero transfer under explicit hypotheses; first work at the level of a finite product of holomorphic factors.
- Relative ABC to rational-base specialization: degree-one normalization and explicit constant comparison.
- Sharp Szpiro to weaker Szpiro: monotonicity and symbolic tower comparisons; no numerical evaluation of huge constants.
- Effective Faltings coset bounds to weaker finiteness consequences: isolate subset and cardinality lemmas.
- Skolem: finite zero-bound implies bounded-search decision, under an explicit decidability hypothesis. Use elementary recurrence fixtures with known zeros.

These are proposed dependency edges, not established proofs of the supplied statements. The December 7 commentary points to several potential redundancy relations. Audit the exact source before turning these into obligations.

## Phase D: DataGoblin / TRM transfer gym

All 41 original files are public frontier holdouts; public exposure means contamination is unknown. Exclude them, their paraphrases and direct derived proof targets from training. Train only independently authored, provable prerequisite problems; record provenance and family/root grouping. Register disjoint synthetic roots before training. Use verified Lean proofs with a standard axiom allowlist (propext, Classical.choice, Quot.sound as needed); reject sorryAx and additional axioms. Keep fresh mutation families for evaluation and avoid training on evaluation feedback.

Proposed first CPU-only pilot: 48 independently generated roots across four prerequisite families (finite product zero reasoning, inequality monotonicity, cardinality implications, recurrence bounded search); 24 train, 12 development, 12 sealed confirmation with family-balanced allocation and no cross-root variants. Baseline: fixed proof budget without a learned lens. Compare against a visit-shared TRM lens with matched token and intervention budget only if a suitable checkpoint exists. Report exact verified solves, per-family outcomes and paired differences. A pilot cannot establish an effect on the original conjectures. Frontier tasks score semantic review and checked prerequisite progress separately from complete proof.

The announced absolute shtuki definition is absent from the statement index. Leave a separate hypothesis register for candidate abstractions and distinguish definitional equivalence from conjectural similarity to IUT. No claim of identification.

## Reproducibility / status

- Local Python synthetic unit tests: 3/3 passed on audit.py, including registry and held-out labels, malformed archive cases and fail-closed pin checks.
- Source download failed: container DNS could not resolve huggingface.co; web mirror open inaccessible. No complete source hash or real file inventory obtained.
- Lean/lake unavailable in local runtime; actual elaboration 0/41, semantic review 0/41, proof verification 0/41. No gym training performed.
- The harness is an inventory and statement replay tool, not a security sandbox or a Lean parser. The compilation path has not been executed; use a separately isolated reviewed workspace. If any assumptions change, commit a dated protocol amendment before readout.

## Agent goal

On a network-capable CPU host, finish Phase A with the exact registered source. Deliver a 41-row audit receipt, all negative results, compatible toolchain pin, and five initial prerequisite obligations with checked proofs where possible. Do not train on the original statements. Run the synthetic self-tests and independently check the receipt before committing to the research/alpoge41 branch. Keep all downloaded third-party source and protected data out of Git. Update the draft PR and verify the exact remote commit and test receipts.

## Phase B evidence gate (2026-12-08 amendment)

The release ledger now has a machine-readable schema and a validator in semantic_ledger.py. Initialize it only after a real inventory exists:

```sh
python research/alpoge41/semantic_ledger.py --self-test
python research/alpoge41/semantic_ledger.py --inventory /private/inventory.json --ledger /private/ledger.json --archive /private/statements_only.tar.gz --init
python research/alpoge41/semantic_ledger.py --inventory /private/inventory.json --ledger /private/ledger.json --archive /private/statements_only.tar.gz
```

The gate requires all 41 registered names, matching source hashes, the original holdout designation, consistent elaboration status, and pinned Mathlib/toolchain metadata for attempted elaboration. A completed semantic row needs an elaboration PASS, a declaration, target, standard reference, comparison evidence, six structured checks and two agreeing reviewer records tied to the same source hash. A negative disposition must identify at least one issue. Review disagreements, elaboration failures, and incomplete reviews stay in the private work log and inventory until adjudicated; do not discard them. The decision to require elaboration for release-ledger closure is a conservative reporting convention, not a claim that failed files cannot be inspected mathematically.

A ledger run without --archive checks the supplied inventory's structure and cross-references only. Even with --archive, report authenticity, reviewer independence, theorem semantics and actual proof verification require separate checks. The statement-only ledger always reports zero frontier proofs verified. Use a separate future proof-evaluation protocol for newly authored candidate proofs.

Local verification: 8/8 semantic-ledger test methods passed, with 24 named adversarial mutations, duplicate JSON key rejection, and invalid archive rejection. Previous inventory tests 3/3 and 19,144 bounded prerequisite replay cases also passed again locally. All test inventories are artificial. Original/HF source retrieval remained unavailable; actual semantic audit and elaboration remain 0/41. Prior hosted Lean checks remained queued. No additional mathematical proof claims.

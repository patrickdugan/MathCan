# MCR-12: corpus admission and theorem reconstruction

2026-12-07. The public MCR corpus is a research source, not an independently held-out evaluation dataset. This tranche supplies an inventory, a conservative family-level routing proposal, proof-state instrumentation and cross-file theorem reconstruction tasks. It does not train a model, certify the analytic theorems or create sealed roots.

## Raw corpus

The registry pins nine raw JSONL Git blob SHAs. The exact inventory contains 2,059 unique IDs in 26 families; 15 repeated exact payloads (15 repeated family inputs, zero conflicting targets) and 264 supplemental records linked to the earlier zero-product strata. Counts include duplicates and supplements. All records retain their original raw status. The audit produces a manifest with source line, mechanism group, proposed routing, exact duplicate reference and supplemental link. Literal canonical JSON equality is not semantic deduplication.

Matrix geometry is reserved as proposed cross-domain transfer source material; topology/gluing as development source material; valuation geometry, finite-characteristic mechanisms and termination as training source candidates. This deliberately imbalanced proposal is not a frozen evaluation split. Fresh private roots, dependency/template audits and prior-exposure screening are necessary before independent confirmation. No public row may be scored as confirm evidence.

## Lean replay

The preparation script recognizes the exact top-level declaration style in eight isolated Lean files and rejects unmatched axiom reports or unsupported syntax. It records source and prefix SHA-256, statements and proof bodies. It inserts trace_state at the start of tactic proofs and before selected subsequent standalone omega tactics. Simple one-line term proofs are wrapped in exact. The original files are unchanged. Generated copies must pass Lean again on the pinned toolchain. The resulting states are observations from successful proof replay, not a full tactic trajectory or a general parser.

The collector fails closed on missing states, missing axiom reports, error diagnostics or axioms outside Classical.choice, Quot.sound and propext. It emits verified_proof_tasks.jsonl, proof_states.jsonl, transfer_tasks.jsonl and proof_receipt.json only after successful compilation. The 12 cross-file source/target pairs omit target proof source from task records; original proof sources remain available in the separate answer-key catalog. These are public-source tasks, evaluation-ineligible.

Run with Node >=18 and the pinned Lean toolchain:

    bash research/resolution_transfer/mcr12/replay.sh

The dedicated workflow archives the manifest, catalog, traces, receipts and logs. At preparation time the raw inventory was audited against GitHub blobs; the proof-state pipeline and new Jordan Lean candidates await hosted replay. No verified state count should be reported until the head succeeds. No model or GPU runs.

## Hosted repair and MCR-13 extension

Run 47753549589 compiled all 51 declarations but failed the plain-text trace parser because Lean emitted unpositioned information messages. The collector now consumes structured `lean --json` diagnostics and fails closed on missing positions, errors, missing states and unapproved axioms. Run 47753952504 completed successfully: 51 declarations (11 axiom-free), 76 states (51 initial, 25 intermediate), and 12 cross-file tasks, all evaluation-ineligible. Artifact: https://github.com/patrickdugan/MathCan/actions/runs/47753952504/artifacts/16031755629. This is the verified pre-MCR-13 snapshot.

Policy MCR12-2 expands the raw registry to ten JSONL files, 2,339 rows and 27 families; exact duplicate and supplemental counts remain 15 and 264, and identical family inputs have zero conflicts. The matrix-geometry group contains 1,464 records. The proof instrumentation now targets 55 declarations across nine files and 14 cross-file tasks; these expanded outputs require new hosted replay. No public row is eligible for independent confirmation.

## MCR-14 extension

MCR-13 hosted run 47754385467 passed both checks: 55 declarations (11 axiom-free), 82 states (55 initial, 27 intermediate), 14 cross-file tasks. Artifact: https://github.com/patrickdugan/MathCan/actions/runs/47754385467/artifacts/16031299056.

Policy MCR12-3 registers 2,609 raw rows across 31 families, 15 exact duplicates and 264 linked supplemental strata, zero conflicts for identical family inputs. The matrix-geometry group now contains 1,734 records. MCR-14 adds five general scalar proof candidates and 24 independently generated closed integer spectral-count candidates. All are public source exercises, not fresh private confirmation roots. The extraction gate targets 84 declarations across eleven files and 17 cross-file pairs; these counts are targets pending the new hosted replay. The finite tasks check arithmetic, not a general spectral theorem. No native model run or training split admission.

## MCR-15–19 extension

MCR-14 dedicated hosted run 47762305941 passed: 84 declarations (35 axiom-free), 116 states (84 initial, 32 intermediate), 17 cross-file tasks. Artifact: https://github.com/patrickdugan/MathCan/actions/runs/47762305941/artifacts/16033778712. The general MathCan check was still running at initial inspection.

Policy MCR12-4 registers 3,161 raw rows across 38 families, 21 exact duplicates and 264 linked supplemental strata, zero conflicts for identical family inputs. The matrix-geometry mechanism group now contains 2,286 records, including the new noncommuting and nonlinear recurrent controls. The new file adds six general arithmetic/functional lemmas and 40 closed mutation certificates, all public. The proof replay targets 130 declarations and 23 transfer pairs pending hosted verification. Literal formula checks do not formalize the Jordan, BCH, observability or local integral theorems. No evaluation admission or native model run.

## MCR-20/21 extension

MCR-15–19 hosted run 47763797219 and the general check passed. The dedicated artifact reports 130 declarations (77 axiom-free), 164 states (130 initial, 34 intermediate), 23 transfer pairs. Artifact: https://github.com/patrickdugan/MathCan/actions/runs/47763797219/artifacts/16034787925.

Policy MCR12-5 registers 3,353 raw rows in 41 families, including 21 exact duplicates and 264 linked supplemental strata. Identical family inputs have zero conflicts. MCR-20 contributes 192 schedule, reconstruction, and singular-counterexample records, and eight new candidate Lean declarations. The expanded replay targets 138 declarations and 27 transfer pairs, pending hosted verification. MCR-21 builds reconstruction prompts from hash-checked original source prefixes and uses four controlled proof arms per distinct target; earlier declarations remain as legitimate context. Oracle replays and rejection controls are mandatory. The deterministic fixed-tactics acceptance count is descriptive only. Public records are not evaluation-eligible; no remote/untrusted model proofs are executed and no native model training is performed.

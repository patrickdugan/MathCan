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

# CERT-DYN-31: singleton rescue on archived radius-40 regions

Stacked on MathCan draft PR #362 at 824366b1e8dcb154800ea31e5963965c7aaab77d. Parent run 47997730610 passed all seven jobs and all 18 producers completed. At per-operand radius 40*2^-30, 474/486 solution labels were certified, 478/486 evaluated, and three full boards certified. Four evaluated labels had insufficient bounds (Fresh-02 cells 65,70; Fresh-06 cells 57,60). Fresh-05 group 7 was censored, leaving its eight cells 56–63 unadmitted. At 48 units, 200/421 evaluated labels were certified and nine groups timed out; at 64 units, 0/405 evaluated labels were certified and eleven groups timed out. All 18 same-run cross-radius nesting comparisons and all 18 reconstructed radius-32 containment checks passed (893952 coordinates in each family). Retain all parent summaries and artifact ZIP digests in parent_summaries.json and parent_aggregate.json. Largest shared previously tested full-board radius remains 32*2^-30=2^-25 until a new whole-board claim is admitted. Cumulative audited Lean declarations remain 106.

## Fixed complement and rationale

Replay exactly the twelve cells in the complement of the parent's admitted 40-unit labels:

| Root | Prior admitted cells | New singleton cells (zero-based) |
|---|---:|---|
| Fresh-01 | 81 | none |
| Fresh-02 | 79 | 65, 70 |
| Fresh-03 | 81 | none |
| Fresh-04 | 81 | none |
| Fresh-05 | 73 | 56, 57, 58, 59, 60, 61, 62, 63 |
| Fresh-06 | 79 | 57, 60 |

The actual Fresh-02 artifact (ID 16139128510, SHA256 5c472e76cb4baced385ff77c3e8c7fcf1864f24af10e39ed16ff38b03c775547) was downloaded and inspected. Its group 8 completed with 6/8 certified cells. The six extra quadratic refinements each recovered their selected objective, while four centered refinements improved bounds without recovering their selected objective. The two remaining minimum scaled surrogate bounds are -8291973842 and -10651282510 in 30-bit grid units. This motivates testing the same correction budget on individual tokens. This is a targeted follow-up selected after observing the parent results, not a fresh-root confirmation.

Do not recapture native H/L states or re-evaluate the upstream block. Use the original authenticated parent radius-40 producer manifest and capture NPZ. Each new singleton uses the same existing DYN-19 BudgetGrid and signed six-method readout with all 97 keys/values and the same frozen solution digit against all eight competitors. The original one-plus-six quadratic and four-centered correction budgets apply per singleton; no new arithmetic relaxation or extra objectives beyond that existing budget. The only numerical change is query grouping. A singleton certificate is conditional on exactly the same archived image, model and source region as the prior groups. The union can then cover the whole solution without rerunning any already-admitted label. All twelve attempts are fixed before this replay. No fallback radius, regrouping, or selective retry.

## Archived evidence and exact identity

The workflow downloads the six exact parent ZIPs using read-only GitHub Actions access and checks their recorded SHA256 digests before parsing. Extract only the explicit r40 member allowlist, with archive/inventory/size checks. Verify the logged parent summary, original run status, manifest and archive identities and all original completed group receipts. Reconstruct the exact restricted rounded binary32 operand box from the archived operands, check native center and wide/outward grid linkage and both output box hashes. Replay the complete parent radius ledger on those unchanged original receipts and verify the resulting admitted indices and group/path accounting against the frozen parent summary. Roots whose prior board was fully certified require only this re-audit.

Each new worker reloads the public checkpoint and pinned source. It reconstructs and checks the exact primary image input and the archived intermediate output, verifies the original producer digest, and requires actual decoded model, source and RoPE identity to match the archived producer. Across hosted runner architectures this identity can fail; record the expected and observed model IDs and admit no new numerical claim in that case. No cross-host equality of new native trajectories is required because the capture is retained byte-for-byte. This evidence chain assumes the inherited trusted numerical implementation and analytic/backend premises; archive digests alone do not prove the neural computation.

## Resource gate

Use one CPU thread, the inherited 6 GiB single-process address-space limit and the original 25-second producer-plus-consumer path cap. Charge the entire original measured producer wall time to every singleton, so its available time is 25 seconds minus that recorded cost. The new worker includes model loading, identity/array checks and numerical readout in its externally measured time. A timeout or over-budget path contributes zero new labels even if it wrote a partial receipt. An earlier grouped readout is not a numerical prerequisite for a singleton and is not charged to its individual path; the earlier selection work remains recorded in the prior shared worker cost. Artifact retrieval, outer restore/ledger audits and dependency builds are separately recorded overhead, not claimed to fit one 25-second path. Report total new worker wall time and prior shared costs. No claim of a 6 GiB process-tree cgroup guarantee or a whole-board union within a single 25-second process.

## Verification and interpretation

rescue_ledger.py independently reuses the audited DYN-30 parent ledger, then requires an exact fixed complement, one receipt per target, unchanged archive, manifest, bridge, input/output and model bindings, integer signed lower margins, strict positive decisions and charged time. Its synthetic suite uses 64 valid mixed parent-negative/censored boards, 768 malformed rescue mutations, 64 timeout controls, 64 zero-margin controls and 64 cross-host model-mismatch controls. CI also gates on the frozen root roster and exact complement. Each original board is independently re-audited, even if no numerical rescue is needed. Successful rescue labels are unioned only with the original admitted labels; failed, overflowed, censored or identity-mismatched attempts are preserved, never promoted. All original parent artifact IDs and new per-cell receipts, process statuses, lower signs and costs remain available. Native and new hosted ledger status require actual CI execution.

The conditional claim remains correctly rounded binary32 injection of independently perturbed representable operands within radius 40*2^-30, followed by the ideal-real two-block transformer map. The prior recurrent computation, internal deployed FP32 transformer rounding, ACT behavior, training-set disjointness and population robustness are outside its scope. No new Lean declarations. Zero QPU and paid model API calls.

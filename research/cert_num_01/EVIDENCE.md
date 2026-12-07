# CERT-NUM-01 evidence ledger (2026-12-07)

| Claim | Evidence | Status |
|---|---|---|
| 320 valid synthetic and 320 paired invalid certificates | reference.mjs, reference_receipt.json | executed; earlier reference CI passed |
| Archived IX-28 receipt custody | original Git blob 3237c4fbee2704c0790f3dc1e981f63d214532a9, SHA256 4cc919caa84ee040ed0c6b853bcfb7a090fcf51069f7ccb02ba0967a6971cfab | independently recomputed on 659534 ASCII bytes and matched |
| Independent angular arithmetic | ix28_replay.mjs, ix28_receipt.json | all 192 nonstructural events replayed; 134 passes, all classifications match; 48 structural events excluded |
| Three selected intermediate witnesses | ix28_mutants.mjs, ix28_mutants.json | 3 accepted, 24 mathematically invalid one-unit perturbations rejected |
| Conditional real-valued probability bridge | lean/IX28Ledger.lean: CertNum01.IX28.fromLedger and three instance theorems | staged; kernel job required |
| Signed integer scalar/packed parity | packed_bench.py, packed_bench.jsonl, packed_bench_meta.json | 55/55 exact; five synthetic pairs; 4 GiB container cap |
| FloatLib packed kernel timing | lean/FloatLibPackedSmoke.lean | staged smoke, no performance claim |
| SymLean integration | lean/KernelSmoke.lean | staged, unbuilt |
| State construction, normalization, Weyl identities and numerical input soundness | original IX-28 ledger | upstream proof obligations; new bridge is conditional |
| Nonlinear native TRM contraction | unavailable checkpoint in current runner | untested |

All new experiments consume zero QPU seconds. The initial exact reference used JS BigInt. The signed benchmark ran in a Linux Python process. Neither is a Lean proof. The three generated instance statements use outward-rounded rational source assumptions and imply a probability radius at most 1/200 if those assumptions hold. The hosted proof job checks axioms and kernel replay; actual logs determine status. The upstream event is a finite synthetic quantum simulation, not hardware or cryptographic-scale evidence.

## First hosted integration attempt

[Run 47740378097](https://github.com/patrickdugan/MathCan/actions/runs/47740378097) on 122109ed: Lean toolchain and pinned dependency resolution succeeded. The four target declarations elaborated and printed exactly propext, Classical.choice, Quot.sound, but warning-as-error failed on four unused bindings; leanchecker was not reached. The job reported maximum RSS 1896712 KiB. Renamed the unused bindings on f223c64. The hosted raw receipt fetch failed with 404 because the source repo is private. The full source was independently read and hashed in the authenticated connector execution, not copied into the public MathCan bundle. Hosted source replay now explicitly reports a skip without an authorized read-only secret; the selected witness replay remains unconditional. The rerun and full FloatLib/SymLean build are outstanding.

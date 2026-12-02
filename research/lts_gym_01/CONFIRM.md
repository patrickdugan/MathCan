# LTS-GYM-03: fresh confirmation and compositional lemma retrieval

## Replay

From repo root, Python 3.10+, CPU PyTorch and SymPy:

    python research/lts_gym_01/transfer.py --out /tmp/lts02
    OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python research/lts_gym_01/confirm.py /tmp/lts02/evaluator.jsonl --out /tmp/lts03
    python research/lts_gym_01/navigate.py /tmp/lts03/private_evaluator.jsonl --out /tmp/lts03/navigation_receipt.json

The complete evaluation data and labels are evaluator-private. Only train rows provide gradient targets or recurrence library entries. Dev remains the original dev. All original test rows are excluded. The fresh generator initially encountered two equivalent phase encodings of a sequence; exact prefix deduplication was installed before training/scoring. Every fresh task has a distinct exact 64-term prefix disjoint from all original 250 prefixes. Four new grammars, 30 problems each. Public deterministic replay, not blind externally sourced conjectures.

## Fresh confirmation

Reuse the unchanged 8-seed CPU training/threshold procedure from LTS-GYM-02. All eight thresholds are 0.5, calibrated on the original dev. 1,920 exact stage certificate evaluations, 120/120 targeted mutations rejected. 952/960 learned-stop successes (each seed 119/120); retry replay on freshly generated certificate outcomes 960/960, 15.537475 mean terms, 1.0083 calls per task (rounded per seed), versus direct overdetermined 18.1333 and one call. Retry is replay of recorded outcomes rather than live controller tool interactions; no wall-time improvement inferred.

## Factor composition

With backward recurrence operator C(z) (constant term one), a factor A(z) applied to an observed sequence gives the truncated residual sequence A(S)s, with S the backward shift. If B annihilates the residual then B(S)A(S)s=0 wherever the residual relation applies. Operators commute, so reusable factors can be composed. A prefix fit alone cannot guarantee a global recurrence. The exact generating-function verifier from LTS-GYM-02 checks the product and the evaluator additionally requires the known minimal degree (full-prefix BM plus global certificate). This is mathematical symbolic evidence; no new kernel proof.

Extract 51 unique training recurrence templates and the eight most frequent irreducible normalized factors via SymPy (multiplicity-weighted support). Zero complete minimal recurrence signature overlap with either dev or fresh test. Each search action sees only the observed prefix and training library, with verifier outcomes returned on demand. All policies share 64-term cap, four-term stages, and a direct BM fallback. Whole-template and compositional policies can preempt the direct candidate; this was a failure mode. Gated policy prioritizes direct BM whenever prefix length exceeds twice its proposed order, otherwise tries retrieval. This guard was designed after seeing the fresh cohort, so gated results are exploratory.

| Fresh policy | solved | mean terms | verifier calls/task | CPU seconds |
|---|---:|---:|---:|---:|
| every | 120 | 14.5 | 3.625 | 0.1259 |
| overdetermined | 120 | 18.1333 | 1 | 0.1598 |
| whole | 120 | 26.8333 | 3.3333 | 6.0371 |
| composed | 120 | 22.3667 | 3.05 | 9.6273 |
| gated | 120 | 14.9 | 1 | 1.9753 |

Gated has 97 composed successes and 23 direct BM, no rejected verifier calls on fresh test. But 16,453 library candidate trials and roughly 12.4x direct overdetermined CPU cost. CPU time excludes certificate construction and training-library extraction common setup, includes direct fitting, retrieval scans and verifier calls; minimal-order lookup is evaluator-only and its one-time setup is not timed. No claim of runtime advantage. Observed term cost needs explicit pricing; fixed per-call costs and proof-search time must be accounted for.

Next: a separate sealed confirmation of the gated rule, cheap structural indexing to avoid scanning 51 whole templates, and comparison to direct search when observations and certificate costs are independently priced. Actual Pocket Goblin, TRM/LDT, Lean and model rollouts remain unqualified. No upstream open theorem claims.

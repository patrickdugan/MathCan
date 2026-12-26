# LTS-GYM-04: cost-calibrated modular navigation

## Reproduce

From repository root, Python 3.10+, SymPy; prior confirmation generation also uses CPU PyTorch:

    python research/lts_gym_01/transfer.py --out /tmp/lts02
    OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python research/lts_gym_01/confirm.py /tmp/lts02/evaluator.jsonl --out /tmp/lts03
    python research/lts_gym_01/cost_nav.py /tmp/lts02/evaluator.jsonl /tmp/lts03/private_evaluator.jsonl --out /tmp/lts04 --repeats 3

Evaluator-private JSONL and per-task outputs remain local; do not expose hidden rows, labels, or minimal degrees to agent prompts or retrieval. The committed cost_receipt.json contains aggregate measurements and cost-grid derivations. Original source run: cost_nav.py blob 4cf9e52b8c60ab20c95380093a6c2b9c159fa1f9. Original raw cost receipt SHA-256 4e8ab78e7df42e33aa1792d1bd95167c57c28708abc24da5e25d20608b0c7f53; per-task results SHA-256 d19a36134d29adafa6cda3071bb2a0bfc74a91d0deed10eae8f03ef8f4f375eb. The aggregate commit recreates the cost grid from measured means; JSON serialization can differ. CPU timings are host dependent.

## Protocol

Retain the 120 training tasks for the 51-template/eight-factor library. Use original dev (50) plus the previously inspected GYM-03 cohort (120) as calibration. Exclude original GYM-02 test and all prior prefixes from 120 fresh tasks in four new grammar families. Zero duplicate prefixes rejected in this run; each fresh task has a certified full-prefix minimal recurrence and rejects one coefficient mutation. These are synthetic public deterministic tasks, not a blinded external conjecture set. Frozen policies and cost grid are specified in the runner before fresh scoring. All policies use the same exact verification and 64-term cap. The evaluator checks minimality against the full-prefix certified order. This is an idealized minimality oracle, not a deployed Lean proof service.

## Modular screening

For a recurrence A with rational coefficients whose denominators are invertible modulo 65537, an exact prefix match implies a modular match. A modular mismatch is therefore a sound rejection of a whole-template candidate. A modular match alone is insufficient. For a factor A, apply it to the prefix and compute the Berlekamp-Massey order of the residual in the finite field. Rank by observed length minus factor degree minus twice residual order; reconstruct the best one or two candidates over Q and require exact prefix fit. Finite-field aliasing can mis-rank factors; the method does not claim completeness of top-k retrieval. The final exact generating-function verifier and direct fallback preserve correctness on the generated instances.

## Fresh results

| Policy | Solved | Terms | Calls | Median-per-task CPU ms, averaged |
|---|---:|---:|---:|---:|
| Every | 120 | 20.4333 | 5.1083 | 1.8636 |
| Overdetermined | 120 | 23.3667 | 1 | 0.8882 |
| Full gated | 120 | 21.3667 | 1.0083 | 24.7311 |
| Modular top-1 | 120 | 21.3667 | 1.0083 | 2.5123 |
| Modular top-2 | 120 | 21.3667 | 1.0083 | 2.7483 |
| Modular atoms only | 120 | 21.3667 | 1.0083 | 2.2462 |
| Modular direct | 120 | 23.3667 | 1 | 1.0712 |

Full and atoms-only gated policies matched on every task's success, observation count, certificate call count and solution source. 60 composed and 60 direct solutions each; full exact factor searches 3928 versus 62 and whole-template exact checks 21008 versus zero. Approximately 11x faster than full retrieval, still 2.53x direct overdetermined CPU cost. Repeated execution uses three runs with policy order shuffled; report mean of per-task median CPU time. Shared library and certificate preparation excluded. Incremental BM is used as a strengthened direct baseline.

## Cost regimes

Define J=CPU_ms + co*terms + cv*verifier_calls, with nonnegative external costs co and cv in CPU-equivalent ms. They are hypothetical marginal costs, not measured token or network charges. Choose the lowest-cost fully successful policy on 170 calibration tasks, then freeze choices across the 5x5 grid co,cv in {0,0.1,1,10,100} before fresh scoring. 24/25 selections match the fresh hindsight-best tested policy. The one mismatch (co=1,cv=100) costs 0.1913714 ms more per task, or 0.1540% of hindsight best. Across the grid, all selected policies solve every task; 14 price pairs improve over always-overdetermined, 10 tie and one is worse. This is selection among seven fixed algorithms, not neural policy training or a proof of global optimality.

Fresh empirical mean break-even of atoms-only retrieval against direct overdetermined is 2*co > 1.3580381 + cv/120. Against verify-every-stage, atoms-only wins if 4.1*cv > 0.3825619 + 0.9333333*co. These are empirical conditional inequalities from measured costs, not universal hardware-independent laws.

Next: end-to-end measurement of real lemma retrieval, observation and verifier latency with a pinned local model. Compare modular screening with indexed mathematical retrieval under equal compute. Keep the exact gate. Lean compiler, actual Pocket Goblin/TRM/LDT integration, local LLM calls, and prospective conjectures remain pending.

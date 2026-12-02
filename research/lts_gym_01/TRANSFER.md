# LTS-GYM-02: exact recurrence discovery and adaptive stopping

## Mathematical contract

Synthetic sequences have p phases. For n=pk+j, phase j is a sum of terms c binom(k,d) r^k. Its rational generating function is a sum of z^j (r z^p)^d/(1-r z^p)^(d+1). Thus a common denominator Q(z) is the product of (1-r z^p) raised to the largest d+1 for that root. Q(0)=1 and the numerator P(z) has degree < deg Q. The first deg Q coefficients of Q times the series reconstruct P exactly.

A proposed backward recurrence C(z)=1+c1 z+...+cL z^L holds for all n>=L exactly when Q divides C P and the quotient has degree < L. This is a mathematical consequence of the generating-function construction, with exact rational arithmetic used to check each instance. Berlekamp-Massey supplies minimal order on the observed prefix; a candidate that also passes the all-n certificate is globally minimal because any shorter global recurrence would hold on that prefix. The generator and certificate are Python, not formal Lean. A targeted mutation adds one to the final coefficient; this is not a comprehensive adversarial suite.

## Reproduce

From repository root:

    python research/lts_gym_01/pilot.py
    python research/lts_gym_01/transfer.py --out /tmp/lts02-private-evaluator
    OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python research/lts_gym_01/train_controller.py /tmp/lts02-private-evaluator/evaluator.jsonl --out /tmp/lts02-private-evaluator/controller_receipt.json

First two commands use Python 3.10+ standard library. Third uses CPU PyTorch, tested with 2.10.0+cpu. Compare results to transfer_receipts.json; wall times may differ. No weights or generated evaluator rows committed. Training file contains train-only stage observations and labels. Controller process also reads dev/test evaluator rows to score its frozen policy, but its optimizer sees only train tensors; threshold selected on dev. Never expose evaluator.jsonl or generator seeds to a solving LLM or its retrieval index. Deterministic public generator is a replay benchmark, not a blind prospective set. Family split is by generator grammar; no theorem-equivalence audit beyond identical row digest rejection. Eight seeds reuse the same 80 test problems; 640 evaluations are not independent problem draws.

## Results

250 tasks, 120 train / 50 dev / 80 test, eight disjoint grammar families. 4,000 certificate checks, 250/250 mutated final recurrences rejected. Fixed 64 terms: 80/80 held out. Stability policy: 80/80 at 28.90 terms. Overdetermined prefix: 80/80 at 27.40 terms. 1,169-parameter GRU proxy, 120 full-batch AdamW updates for each of eight seeds: 634/640 at 24.88125 terms. CPU training and evaluation elapsed 3.290 seconds in this runtime; no token or wall-time speedup inferred from sample count.

The exploratory post-hoc retry analysis reuses recorded certificate outcomes, with four additional observations per rejection until a certificate succeeds or the 64-term cap is reached. 640/640, 24.91875 terms and 1.009375 verifier calls per task. Checking every stage: 640/640 equivalent repeated outcomes, 24.90 terms and 6.225 calls per task. The retry analysis uses the already examined test set; confirm on fresh sealed families before making performance claims. The real cost of each verification and the solver cost of acquiring terms remain unmeasured.

## Integration contract

Use six causal features per checkpoint: observed length, recurrence order, ratio of order to observed length, clipped coefficient bit width, clipped stability count, excess observations over twice order. Controller action is request four further terms or ask an exact verifier to certify the current recurrence. For DataGoblin/Pocket Goblin, wire that action through the existing local tool interface; do not expose the algebraic oracle or hidden labels to the navigator. For EvalMath, record exact success, observed terms, verifier calls, model tokens, solver CPU time, and verifier CPU time separately. Include fixed, stable, overdetermined, verifier-every-stage, and learned arms. This is an interface proposal, not a wired MCP adapter. No Inkling or Bonsai calls made. Actual DataGoblin TRM/LDT weights were not used.

Next: independently replay the six candidate Lean lemmas from LTS-GYM-01 using MathCan's pinned 4.35.0 toolchain, formalize the generating-function soundness certificate, and qualify the retry policy on fresh family-held-out instances. A later external conjecture cohort must be sealed before any training/retrieval access.

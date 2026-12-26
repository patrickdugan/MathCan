# LTS-GYM-05: local model qualification

## Protocol

48 deterministic new synthetic tasks, 12 each of four new grammars. Exact 64-term prefix exclusion against all 490 previous tasks; the public generator is a replay benchmark, not a secret or a prospective external conjecture set. Each task is certified with the exact generating-function gate and one targeted coefficient mutation. Frozen dataset SHA-256: 3fae1a49dea37931744adb18c71618848e064460692b9ddb137b2c5afcac07e2. The model sees observed terms and action results only. The evaluator retains hidden rows and certified minimal order. The verifier is an idealized exact recurrence/minimality oracle, not a Lean proof checker.

Four arms (same 8 starting terms, 4 terms per observe, 64 cap; 20 model calls and 4096 server-reported completion tokens per episode, at most 512 per call; temperature zero and seed zero):

- bare: observe and submit; first submission ends the episode without feedback.
- verify: observe and submit; failed global/minimality check permits retry.
- fit: exact BM fit on visible prefix and verifier feedback.
- retrieve: fit and verify plus modular factor retrieval from original training tasks only.

The local adapter requires explicit --live and --model, checks /v1/models, uses numeric loopback addresses only, disables redirects and proxy routing, and never falls back to cloud inference. It accepts a local API key from LTS_LOCAL_API_KEY if needed. Token usage is required. Model IDs and reported token counts are server assertions, not independent weight or tokenizer attestations. Set the actual model ID, and record the local checkpoint hash and server revision separately. The token cap is server-enforced per request; if a reply has missing/invalid usage the episode fails. The runner records attempted calls and successfully accounted responses separately; inference latency totals include successful accounted responses only. No external network requests from the runner. No actual Pocket Goblin, TRM, LDT or Lean integration. Fixture tests are scripted and establish interface behavior only.

## Replay and run

From repository root, Python 3.10+, SymPy, CPU PyTorch for the earlier confirmation step. Use private directories outside the retrieval/training tree. If previous evaluator files exist, reuse them instead of regenerating.

    python research/lts_gym_01/transfer.py --out /tmp/lts02
    python research/lts_gym_01/confirm.py /tmp/lts02/evaluator.jsonl --out /tmp/lts03
    python research/lts_gym_01/cost_nav.py /tmp/lts02/evaluator.jsonl /tmp/lts03/private_evaluator.jsonl --out /tmp/lts04 --repeats 1
    python -m unittest discover -s research/lts_gym_01 -p test_qualify_local.py -v
    python research/lts_gym_01/qualify_local.py --original /tmp/lts02/evaluator.jsonl --confirm /tmp/lts03/private_evaluator.jsonl --previous-fresh /tmp/lts04/private_fresh.jsonl --out /tmp/lts05

After starting the existing local Inkling llama.cpp server, retrieve its model ID from http://127.0.0.1:8080/v1/models. Substitute that ID for MODEL_ID below. Smoke run: one task per family, all four arms. Full run uses 12 per family, includes smoke tasks (report the overlap; exclude those four for a strictly unexposed analysis). Use separate output directories to avoid overwriting receipts. These commands work with PowerShell using Windows paths in place of /tmp.

    python research/lts_gym_01/qualify_local.py --original /tmp/lts02/evaluator.jsonl --confirm /tmp/lts03/private_evaluator.jsonl --previous-fresh /tmp/lts04/private_fresh.jsonl --out /tmp/lts05-smoke --count-per-family 1 --live --base-url http://127.0.0.1:8080/v1 --model MODEL_ID
    python research/lts_gym_01/qualify_local.py --original /tmp/lts02/evaluator.jsonl --confirm /tmp/lts03/private_evaluator.jsonl --previous-fresh /tmp/lts04/private_fresh.jsonl --out /tmp/lts05-live --live --base-url http://127.0.0.1:8080/v1 --model MODEL_ID

## Observed receipt

48/48 for all three symbolic policies. Mean terms 22.25 every stage, 24.8333 overdetermined, 22.75 modular atoms. CPU ms/task (single run) 2.5452, 1.0372, 2.5419. 10/10 fixture tests passed. The real-model preflight on the available runtime returned HTTPError (404 from /v1/models); exit code 2 and zero chat completions attempted. No live model claims. Lean unavailable. Exact baseline and preflight receipts are included. Dataset generation, hidden labels and model events stay evaluator-private. Only aggregate results should be published by default.

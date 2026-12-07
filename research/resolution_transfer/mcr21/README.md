# MCR-21: executable Lean reconstruction gym

2026-12-07. This is a CPU-only proof-replay and verifier smoke test on public MathCan material, not a sealed benchmark or a model training run.

## Task construction

Consume the MCR-12 kernel-verified task and transfer files from the same CI run. Group cross-file transfer pairs by distinct target declaration. Reconstruct the source prefix before the target using the recorded source line and SHA-256 hashes. The original target proof and all later declarations are excluded; earlier declarations remain available as legitimate context. Rename the target to a fresh theorem name, keeping its statement and types unchanged. Exemplar statements and proofs come only from separately selected cross-file source declarations. The prompts and answer keys are emitted separately. Prior related public proofs in the prefix can make a task easy; the construction does not establish independent test isolation or semantic deduplication.

## Candidate arms

- oracle: replay the original target proof source, preserving tactic or term form.
- fixed_tactics: a deterministic short Lean tactic sequence (assumption, rfl, decide, omega), without a model.
- wrong_type: a deliberately ill-typed proof; must fail Lean compilation.
- forbidden_sorry: an admitted proof; Lean may compile it, but the transitive axiom report must contain sorryAx and the verifier must reject it.

Each candidate is compiled in its own file/process under the repository's pinned Lean toolchain. The verifier requires successful Lean exit, no error diagnostics, one unambiguous axiom report for the freshly named target, and only the policy's standard allowed axioms. Oracle and rejection controls are hard gates. The fixed-tactic arm is descriptive only; its acceptance count is neither a model score nor evidence of transfer/generalization. No external model is called.

## Security and reproducibility boundary

The harness executes only the four trusted, internally constructed proof candidates above. Lean is a programming environment; this is not an isolation boundary for arbitrary untrusted model output. Before accepting remote candidates, use separate restricted processes/containers, no network or credentials, filesystem and resource limits, and a parser restricting candidates to the intended proof body; add defenses against altered statements and command injection. The prefix is hash-checked, the target statement is immutable within this controlled runner, and candidate file hashes and structured compiler logs are archived. Public prompts, answers, and proof states remain evaluation-ineligible.

Run after the existing MCR-12 replay:

    node research/resolution_transfer/mcr21/reconstruct.mjs research/resolution_transfer /tmp/mcr12 /tmp/mcr21

Output: prompt_tasks.jsonl, answer_keys.jsonl, attempts.jsonl, receipt.json, case sources and logs. A hosted workflow result is required before any acceptance counts are claimed. The current tranche adds no model scores and no sealed evaluation roots.

# LTS-GYM-01: periodic mathematical compactification

2026-11-30. Retrospective CPU pilot; no new upstream solution or model training claimed.

## Source and scope

See manifest.json for the statement and proof Git blob identifiers observed on upstream main, merged shortening PRs, credits and reported character counts. A322108 PR 66184 and A262147 PR 66182 were both merged on November 29. The upstream theorem statements encode an arithmetic spiral model and a block recurrence. They do not by themselves verify that these models faithfully represent all original geometry. The direct OEIS pages were inaccessible (403); provenance is the actual upstream files and PR metadata. No original proof bytes are redistributed here. Attribution: OEIS Foundation, Drew Edgette, Bradley Klee, Colin Barker, and the upstream contributors; shortening PR account LukasWesemann. The GLM model attribution comes from the social post and has not been independently established.

## Mathematics

A322108: C(m) = sum_{i=0}^{m-1} floor((i+2)/2). Splitting m by parity gives C(2k)=k(k+1), C(2k+1)=(k+1)^2. Thus 4C(m)=m(m+2)+m%2. With T(n)=n(n+1)/2, distance(n)=C(T(n))-C(T(n-1)+1)+1 for n>=1. Substitution gives distance(n)=(n^3-n^2+3n+c[n%4])/4, c=(0,1,2,1). The finite oracle independently walks the bounding rectangle.

A262147: b0=3, b_{2k+1}=7b_{2k}+94, b_{2k+2}=7b_{2k+1}+206. Hence b_{2k+2}=49b_{2k}+864. The fixed-point translation gives b_{2k}+18=21*49^k by induction. Also b_{2k+1}=147*49^k-32. The six readouts are A_p*49^k+B_p with A=(21,21,147,147,21,147), B=(-18,-8,-32,-22,-2,-6). The divided readout is exact because (147*49^k-14)/7=21*49^k-2. Every phase obeys the characteristic polynomial (X-1)(X-49), hence a[n+12]=50*a[n+6]-49*a[n]. This is a derived closed form of the arithmetic statement, not a novelty claim.

## Reproduction

Run python research/lts_gym_01/pilot.py using Python 3.10+. The manifest records the exact finite receipt observed in the authoring runtime. The two negative controls are omission of the mod-four correction and mutation of 49 to 48. They are targeted mutations, not a general falsification guarantee.

Run lake env lean research/lts_gym_01/BarkerAffine.lean with MathCan's pinned Lean 4.35.0. Six candidate core-Lean lemmas, with axiom reporting, are isolated from MathCan.lean until replay succeeds. No Lean executable was available in the authoring runtime. Full upstream proof checking requires the upstream pinned Mathlib setup; use the upstream VERIFY.md and tools/check.sh in a disposable, network-isolated environment without secrets. Do not evaluate submitted untrusted Lean in the host environment.

## Gym contract (proposed, not yet executed)

Start with two public solved seeds. Solving arm sees statement and allowed library only; an independent evaluator keeps reference proofs and counts out of its retrieval index and prompt. Public model pretraining contamination cannot be excluded. Compression arm may separately see the original long proof and must preserve the exact statement. A future prospective cohort must be timestamped before any agent sees the targets, and screened against the training and retrieval corpora by family and theorem equivalence. Do not mix procedural siblings across splits.

A: local LLM alone; B: local LLM with verifier; C: B with Pocket Goblin retrieval; D: C with TRM navigation; E: D with adaptive LDT depth; F: E with training-only reusable invariant library. Use eight fixed seeds, paired across arms, max 4096 generated tokens, 300 CPU-seconds for proof search/checking per task, 6 GiB RAM cap for verifier processes; record actual model inference cost separately and match it across arms. Report timeouts and resource errors in denominators. Freeze exact model identifiers, toolchain, target digest, retrieval snapshot, seeds and budgets before execution.

Record target digest, model and checkpoint, arm, seed, allowed imports, proof bytes, elaboration result, axiom audit, failure reason, model tokens, verifier CPU time and peak RSS. A valid proof passes the upstream statement-preserving verifier and axiom policy. Compare source characters using upstream prooflen.py at a pinned revision; report proof-term size and wall time separately. A failed proof scores zero; compare paired success rate before proof length among jointly solved tasks. Record intermediate lemmas, attempted transitions and measured retrieval costs for future TRM/LDT supervised repair. Never export held-out proof trajectories into the training lane.

Next: validate Lean candidates, build family-disjoint synthetic periodic affine and polynomial tasks, freeze prospective cohort, run CPU-local Inkling/Bonsai qualification and integrate actual EvalMath and DataGoblin adapters. This branch includes a pilot oracle, source manifest and proposed protocol, not a complete gym runner or trained model.

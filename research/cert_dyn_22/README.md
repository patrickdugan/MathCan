# CERT-DYN-22: later H-visit stability and task accuracy

Stacked on #342 at 260218d6df94f9132074d772c83cd6ba1211f8c9. DYN-21 hosted run 47804356008 passed all four jobs and completed all 24 native arms. Independent exact cover verified all six frozen puzzles uniquely solvable and rejected 24/24 invalid roster entries. Retained parent_batch_0.json through parent_batch_2.json carry source, job and artifact provenance and per-cell summaries. parent_aggregate.json records descriptive results. The cumulative audited Lean declaration inventory remains 95; DYN-21 and DYN-22 reuse prior arithmetic and proof components.

## DYN-21 result and decision

Across the 48 predetermined blank cells, the native FP32 prediction after the first H update agreed with the unique solution on 9/48 (18.75%). Point enclosures certified 48/48 predicted labels. At upstream radius 2^-24, the original method certified 46/48, including eight correct and 38 incorrect predictions, with four all-eight roots. At 3*2^-25, original certified 43/48 and polarized 44/48 (all-eight roots 2/6 and 3/6); eight certified labels were correct in each method. Mean arithmetic times per arm at the larger radius were 12.91 s original and 19.58 s polarized. This is a six-root descriptive result, not evidence of generalization to the training distribution. The stability certificates preserve wrong predictions too. Polarization's single extra certified label does not justify continuing the more expensive method on these roots.

## Frozen trajectory protocol

Reuse the exact DYN-21 roster, SHA256 e627a38185535bc2f54e86e87d608b2592286c103260e61401f62f24f9e96159, same public checkpoint, stored FP32 weights and pinned BPD source. No root or cell changes. In the pinned PureSudokuTRM, one H visit executes six L updates followed by one H update. Carry both H and L states between consecutive native act_step calls with h_cycles=1, with fixed encoded puzzle, no halting, reset or intervention. Native CPU FP32 math SDPA, torch.no_grad, one thread. Each diagnostic process additionally verifies exact state parity between three consecutive one-cycle calls and one three-cycle call from the same initial state. This verifies grouping for the native diagnostic and is not a proof about ACT deployment.

For each root run a diagnostic process through H visit 24, preserving intermediate results after every visit. Record all 81 digit argmaxes, selected-eight digits and accuracy, all blank-cell accuracy, given-cell agreement, exact-solution agreement, selected ties, minimum native top-two margin, distinct selected digits and elapsed time. Solved means the full 81-cell argmax equals the independently verified unique solution. Native FP32 diagnostics are empirical, not a rounding certificate. Report complete per-visit denominators; partial trajectories remain available on timeout.

## Frozen certificate arms

Each root has five independent capped processes, 30 total:
1. Diagnostic trajectory through H24.
2. H3, original 36-bit upstream checker at common-grid radius 64*2^-30 (2^-24).
3. H12, point-enclosure control, same original checker.
4. H12, radius 64*2^-30.
5. H12, radius 96*2^-30 (3*2^-25).

This is follow-up work on the previously exposed six-root roster. The H visits, radius grid, and method are fixed before the new trajectories run. Do not choose a different visit after inspecting predictions. Capture the final target H visit's two-block input and output via the existing hook roster, checking the 28 hook events and exact native intermediate linkage. Only those two blocks are certified, conditional on a coordinate box around the captured input. The preceding H/L trajectory supplies the center and incurs native computation cost; it is outside the interval proof. Reuse unchanged DYN-18 WideGrid, outward regrid to the existing 30-bit final interface, DYN-19 BudgetGrid, and the same 64 signed digit-competitor objectives. The original method avoids polarization's measured cost. Fixed symmetric target containment is diagnostic only. Record per-cell stability and certified agreement with the solution separately. Match native centers against the same-visit diagnostic where available.

## Custody, CPU gate and interpretation

The exact job replays the frozen generator and independent exact-cover audit before native jobs. Three CI batches, two roots per batch and ten arms per batch. Each process has the same 25 s wall cap and 6 GiB single-process address-space limit, one CPU thread; dependency builds separate. Setup, native trajectory, and certificate construction are charged to the same process cap. Atomic partial receipts retain per-visit diagnostics and complete stage evidence. No timeouts count as completed certificates. Store actual process status, visit count, upstream/downstream status, elapsed time, memory, roster digest and box hashes. Compare full-run success only at the declared H visit and radius; preserve censoring and report per-root results, no cell-independence inference.

If later visits produce substantially more correct predictions, report their local certified correctness and identify the next recurrent linkage experiment. If accuracy stays low or computation is censored, investigate source/checkpoint fidelity and model inference budget before further numerical tightening. No full puzzle-correctness, earlier recurrent trajectory, deployed FP32 rounding, training-set-disjointness or generalization claim. Zero QPU or paid model API use.

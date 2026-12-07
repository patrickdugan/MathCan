# CERT-DYN-14: joint quadratic remainder for one unresolved native objective

Stacked on MathCan draft PR #324 at 44035682657aa6639aa6f392d542c91fed672aa5. That commit's CERT-DYN-13 run 47768866385 and repository mathematical checks passed. All five curvature lemmas passed kernel replay/axiom audit (66 cumulative declarations through DYN-13).

## Verified parent frontier

The retained parent_native_summary.json contains the native stdout summary and links it to job 146460279053 and artifact 16036857869. At radius 3*2^-15 (0.000091552734375), DYN-13 certified all eight selected digit labels, versus seven for DYN-12. Minimum scaled surrogate lower bound 82198210/2^30, arithmetic time 1.8040 s. This is 1.5 times DYN-12's 2^-14 and 1536 times DYN-06's 2^-24. At 2^-13 DYN-13 certified seven; the minimum scaled surrogate lower bound was -348771485/2^30. No instability or changed-label conclusion follows from failure of a sufficient lower bound. All results use the same exposed board and eight predetermined cells.

## Derivation

DYN-13 gives the exact first-order expansion of each pre-final-RMS signed margin around its captured post-attention h midpoint. Its gated-product remainder for hidden displacement d is the sum over gates of

    beta_i * (Gd)_i * (Ud)_i + gamma_i * (Gd)_i^2,

where beta_i = C_i f'(g0_i), gamma_i = C_i * (f''(xi_i)/2) * u_i for an intermediate xi_i in the certified gate segment. C is the signed fused down/readout row. The analytic Taylor theorem supplies xi_i; DYN-13's directed sigmoid and curvature intervals enclose gamma_i, including sign uncertainty. The beta intervals are independently enclosed. The true coefficients may depend on one another and on d; all comparisons below hold pointwise for every admitted coefficient.

Let r_j=max(abs(d_j lower),abs(d_j upper)). Normalize d=diag(r) z, |z_j|<=1, taking z_j=0 when r_j=0. Let A=G diag(r), B=U diag(r). Lower gamma_i to its exact grid lower endpoint L_i, valid because it multiplies a square. Choose exact grid beta midpoint m_i and bound its error by e_i>=|beta_i-m_i|. The aggregate error E=sum_i e_i Dg_i Du_i uses existing absolute upper bounds for the gate and up deviations, with upward grid rounding. Then the true remainder is at least

    z^T Q z - E,
    Q = A^T (diag(L) A + diag(m) B).

Q need not be symmetric. Its entries are enclosed with the existing directed interval products and guarded integer-exact binary64 dot backend. For each unordered pair, use U_ij=max(abs(lower(Q_ij+Q_ji)),abs(upper(Q_ij+Q_ji))). Let l_i be the diagonal lower bound. Two sufficient lower bounds on z^T Q z are:

    pairwise = sum_i min(0,l_i) - sum_{i<j} U_ij
    Young = sum_i min(0,l_i - (sum_{j!=i} U_ij)/2).

The Young bound follows from |z_i z_j|<=(z_i²+z_j²)/2, then 0<=z_i²<=1. It permits nonnegative diagonal terms to offset adverse cross terms. Sum on the integer grid with Python arbitrary-precision integers; round the final half downward. Intersect max(pairwise,Young)-E with the old signed remainder lower bound. If the improved lower exceeds the old upper, fail closed.

The native procedure selects the minimum unresolved DYN-13 scaled surrogate objective (one token/competitor pair) per radius, deterministically, skipping if all 64 lower signs are positive. Construct only that objective's quadratic matrix (512x512 from 1536 gate rows). This is adaptive certificate construction on exposed development data, not fresh-root confirmation. No search for a favorable evaluation cell. The existing affine offset increases by an exact grid delta>=0. Since sigma(y)>0 and sigma(y)>=sigma_min throughout the first-RMS residual box, the original scaled surrogate lower bound can be increased by floor_grid(delta*sigma_min). Compute sigma_min via exact integer square comparison. Preserve all other objective lower bounds and the previously certified signs. Overflow falls back to the old bound and is recorded. The reported baseline surrogate width pertains to the old surrogate only; the new result is a lower sign, not a new enclosure of the original margin.

## Independent exact reference

quadratic_audit.mjs uses 128 constructed small integer gate/up matrices with deliberate opposing coefficient patterns. All 128 improve over independent per-gate negative budgets. The Young bound exceeds the pairwise bound on 107 cases; three cases reach nonnegative lower bounds. The old/new aggregate negative-budget ratio is 8.9587759339 (88.84% reduction). Exact lattice evaluation checks 11520 quadratic identities and lower enclosures. Sixteen exact zero-cancellation controls attain the lower endpoint and reject a one-grid-unit inward shift. The continuous validity follows from the explicit inequalities, not from lattice sampling. This family is intentionally cancellation-heavy and uses fixed exact coefficients, so its ratios cannot predict native gains with interval-valued coefficients.

CertJointQuadratic.lean stages five algebraic lemmas for Young's pairwise inequality, diagonal unit-box bounds, coefficient square lowering, midpoint mixed-product error, and a scaled affine offset increment. General finite-matrix enclosure, analytic SiLU theorem application, backend semantics, and complete native implementation are not kernel formalized.

## Native protocol

Same public hash-pinned 7M TRM checkpoint, source, exposed board, first H-update last block, all 49664 coordinates and eight output labels as DYN-13. Exact decoded FP32 weights and stored RoPE; ideal-real softmax, SiLU, RMS. Grid 2^-30. Paired radii 0, 3*2^-15, 7*2^-16, 2^-13, 3*2^-14, 2^-12. Compare DYN-13 against one-objective refinement with fallback. Charge all construction, including baseline re-evaluation. One CPU thread, 6 GiB single-process virtual-address cap and 25 s per paired radius; retain timeout/overflow/other failed arms. Record selected objective, coefficient error, both quadratic lower bounds, old/new remainder, sigma_min, old/new scaled lower sign, whether that objective and all competitors of its digit are certified, runtime and peak RSS. No native claim before hosted success. All 64 objective intervals and end-to-end FP32 execution are not proved in Lean. Complete recurrence, fresh board generalization and puzzle correctness remain open. Zero QPU/paid API use.

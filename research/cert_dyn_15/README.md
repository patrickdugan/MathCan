# CERT-DYN-15: common-denominator attention ratio and fused value projection

Stacked on MathCan draft PR #330 at 7cab90f6033b9888af79361fd032dd15f100458d. The parent run 47790852667 passed exact reference, native execution and the five-declaration kernel audit; repository mathematical checks also passed. Cumulative audited algebraic declarations through DYN-14: 71.

## Verified parent result

DYN-14 recovered the limiting token 2/competitor index 3 at radius 2^-13. The scaled surrogate lower bound moved from -348764774/2^30 to +194183182/2^30. The targeted quadratic lower remainder was -82321602/2^30, compared with -543166909/2^30 previously, about 84.8% reduction of the negative budget. Native candidate arithmetic time 2.3057 s, of which 0.3285 s was the quadratic construction and lower bound. All eight fixed labels certify at 2^-13 (2048 times the original DYN-06 radius 2^-24); seven certify at 3*2^-14 and three at 2^-12. At 3*2^-14 the selected lower sign remained negative even after quadratic refinement. Retain all six arms and their artifact provenance in parent_native_summary.json. These are sufficient block-local label certificates on one exposed board, not a robustness radius of the entire recurrent model.

## Ratio certificate

For one head/query/objective, the signed weighted value is
    F = sum_i e_i v_i / sum_i e_i,
where e_i=exp(score_i-shift)>0 and the same shift is applied to every score in the row. The existing directed interval exponential routine gives independent mass intervals [a_i,b_i] enclosing e_i, using a common exact grid shift from the maximum score upper endpoint. The actual mass sum is strictly positive even when the lower grid endpoints are all zero. The value intervals [l_i,u_i] may depend on these masses; using them independently is a sound relaxation.

For a proposed lower endpoint t, check exactly
    sum_i min(a_i*(l_i-t),b_i*(l_i-t)) >= 0.
For an upper endpoint t, check
    sum_i max(a_i*(u_i-t),b_i*(u_i-t)) <= 0.
Nonnegative weights and a positive denominator prove the appropriate ratio inequality. The finite extrema routine sorts the fixed value endpoints, starts at the mass lower corner, and scans threshold corners by raising each mass to its upper endpoint in increasing-value order for minimization and decreasing order for maximization. Ignore zero-denominator corners. Compare candidate fractions by arbitrary-precision integer cross products. Floor the minimum and ceil the maximum on the value grid. The dual residual is checked independently at each rounded endpoint; the attaining corner additionally witnesses tightness to one grid unit. No floating-point division, optimization tolerance or normalization error enters the ratio certificate. The optimum is for this independent exponential/value box, not the full correlated softmax attention map.

The earlier simplex certificate relaxes masses to independent normalized probability intervals and sum p_i=1. Compute it separately, compute the ratio on the same signed projected value intervals, and intersect both. Preserve common exponential denominator dependence.

## Fuse value projection

For the signed objective row c and head output projection O_h, the projected value for source token x_i is c O_h W_v,h x_i in column-vector notation. The actual code uses row-vector layouts and the exact transposes of the stored weights. Precompose the signed objective with O_h, then W_v,h, before multiplying the token input box. This retains signed cancellation across value coordinates that otherwise share a single uncertain input. Intersect with the previous projected-value interval, evaluate the common-denominator ratio again, and intersect all attention-objective enclosures. Forward hidden/logit enclosures and DYN-13 Taylor expansion are unchanged. The DYN-14 targeted quadratic refinement then selects at most one worst unresolved objective using the new lower signs. Adaptive target choice can differ from the baseline, so report both actual paired counts; the original simplex bound remains an available enclosure, but a previous one-objective refinement is not automatically repeated if the target changes.

## Exact reference and formal scope

ratio_audit.mjs tests 128 constructed nonnegative mass/value boxes, including 15 boxes with zero total lower mass. All 256 fractional extrema match the independent exhaustive vertex oracle, with 12482 positive-denominator corner evaluations. 113/128 improve on the coordinatewise probability-box simplex enclosure; aggregate old/new interval-width ratio 1.2061867121, equivalent to 17.09% reduction. All 256 one-grid-unit inward mutations violate an attaining corner; two constant-value controls preserve the exact constant. These synthetic fixtures validate the ratio algorithm, not native radius improvements. The native runner also contains an exact shared-value-row cancellation control. CertRatio.lean stages five dual threshold and nonnegative weighted value lemmas. The full ratio enumeration, interval exponential/weight ingress semantics, and entire neural checker remain outside the Lean kernel proof.

## Matched native protocol

Same hash-pinned public 7M TRM checkpoint, source, exposed Sudoku board, first H-update last block, 49664-coordinate input box, eight predetermined labels. Ideal-real arithmetic with exact FP32-decoded stored weights/RoPE, mathematical softmax/SiLU/RMS; guarded binary64 exact integer contraction backend as DYN-11. Grid 2^-30. Paired radii 0, 2^-13, 5*2^-15, 3*2^-14, 7*2^-15, 2^-12, 3*2^-13, 2^-11. Compare DYN-14 baseline with ratio plus fused-value certificates using the same one-objective quadratic budget; report actual labels, lower signs, chosen objective, ratio-only and additional fused-value width changes, projected-value width and counts, fractional extrema count, exact-backend stats, arithmetic time and peak RSS. One CPU thread, 25 s per matched process and 6 GiB virtual-address cap; dependency builds separate. Overflow/timeouts remain failed or censored, not passes. No QPU or paid model API. This is still a conditional ideal-real final-block certificate, with no upstream H/L trajectory, deployed FP32 roundoff, puzzle correctness or fresh-root confirmation claim. The research protocol uses a single-process cap rather than a process-tree cgroup guarantee.

Next decision after the matched receipt: if the common denominator and signed value-map improvements do not recover the next radius, transport a centered softmax first-order objective through Q/K/V jointly and enclose the score bilinear and softmax covariance remainder. Do not infer a native improvement from the synthetic result.

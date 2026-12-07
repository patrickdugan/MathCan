# CERT-DYN-16: centered signed Q/K/V transport

Stacked on MathCan draft PR #332 at 732e7847be99e0dbc6bdf890f05aeb4b5d6f641d. Parent run 47792903629 passed exact reference, native execution and all five ratio lemmas with permitted axioms. Cumulative audited declarations through DYN-15: 76. The verified native parent summary is retained as parent_native_summary.json, with source commit, job 146539348475 and artifact 16047008316. Full per-cell data remain in the Actions artifact.

## Verified parent frontier

DYN-15 preserves all eight preselected labels at coordinate radius 7*2^-15, 1.75 times DYN-14's 2^-13 and 3584 times DYN-06's 2^-24. At that radius the candidate minimum scaled lower bound was 83391107/2^30, arithmetic time 2.8715 s. Maximum signed attention-objective interval width decreased from 1.82857 (probability simplex) to 1.50532 (common-denominator ratio) to 0.807016 (ratio with fused value map). All 64 signed objectives tightened. At radius 2^-12, DYN-15 preserves six labels versus three for DYN-14; at 3*2^-13 it preserves one. These are sufficient ideal-real last-block certificates, not measured adversarial distances or recurrent robustness.

## Centered attention expansion

Fix an actual signed objective row c from the DYN-13 positive-denominator surrogate. Although its coefficients are enclosed in intervals, fix the same row along each expansion. Choose x0 to be the exact coordinate-grid midpoint of the last-block input box, and d=x-x0. The ideal-real linear Q/K/V maps use exact FP32-decoded stored weights and stored RoPE constants.

For each head and selected query, write q=q0+dq, k_i=k0_i+dk_i. The score increment is exactly

    ds_i=(dq dot k0_i + q0 dot dk_i + dq dot dk_i)/sqrt(D).

D=64 for the pinned native block, so the scale is exactly 8. The signed projected scalar value has v_i=v0_i+dv_i with v_i=c O_h W_v,h x_i in column-vector notation. Keep the value projection precomposed as in DYN-15. Center attention weights p0 are enclosed by the directed softmax on the center scores, without overwriting the full-box score enclosure. Let F0=sum p0_i v0_i and alpha_i=p0_i*(v0_i-F0). For the actual score and value increments, interpolate s(t)=s0+t ds and v(t)=v0+t dv over t in [0,1]. This is a segment in score/value space; it is not an assumption that Q/K bilinear scores are affine in the input along the input segment.

With E_t denoting expectation under softmax(s(t)), the derivative identities are
    F'(t)=E_t[dv]+Cov_t(v(t),ds)
    F''(t)=2 Cov_t(dv,ds)+E_t[(v(t)-F(t))*(ds-E_t[ds])^2].
Therefore
    F(1)=F0 + sum p0_i dv_i + sum alpha_i ds_i + R.
For ranges a=range(dv), b=range(ds), c_range >= range(v(t)), Cauchy-Schwarz and the bounded-range variance inequality give |Cov_t(dv,ds)|<=a*b/4. The centered third moment is bounded in absolute value by c_range*b^2/4. Taylor's theorem yields |R|<=a*b/4+c_range*b^2/8. Compute a,b,c_range from the directed boxes across every token of the head; the v0+dv enclosure includes the entire value segment since the deviation enclosure includes zero. Sum the remainder across heads, round each rational upper bound outward on the integer grid, and retain the exact interval for sum alpha_i*(dq dot dk_i)/sqrt(D) separately.

Transport all first-order signed contributions to the original input coordinates before evaluating the displacement interval. The value row is p0_i*c O_h W_v,h. The key row is alpha_i/sqrt(D) times the query center pulled back through the fixed key RoPE and K map; the query row sums alpha_i/sqrt(D) times the key centers pulled back through query RoPE and Q map. Add the query contribution at the same selected source token even when it is also a key. The adjoint of diag(cos)+diag(sin) rotate_half is diag(cos)+rotate_half^T diag(sin); no orthogonality premise is needed for stored dyadic RoPE. Combine all heads and the direct residual row before the single signed interval dot with d. The center term includes c dot (x0_query-y0) plus sum F0, where y0 is the original pre-first-RMS midpoint used by the DYN-13 surrogate.

The resulting interval concerns the same c dot (y-y0) that DYN-15 bounds with ordinary and common-denominator attention methods. Intersect it with the previous linear interval; disjoint intervals fail closed. Improve its lower endpoint only, leaving the old center and norm remainder lower endpoints intact. Preserve the exact DYN-15 targeted quadratic correction on its original chosen objective. The centered refinement selects at most four still-unresolved signed objectives after that correction: first the worst per unresolved token, then remaining worst signs, deterministic index ties. No previous positive sign is discarded. Any overflow falls back to the previous lower bound. The displayed old surrogate width remains a baseline diagnostic, not an upper bound on the true margin.

## Exact and Lean checks

centered_attention_audit.mjs executes 128 constructed integer Q/K/V cases. It verifies 256 exact transported first-order and score-bilinear identities, 4096 exact rational probability-moment and centered-third-moment identities, 4096 variance/covariance/curvature range checks, and 128 uniform-score-shift controls. The sampled distributions are arbitrary normalized nonnegative masses, including zero coordinates, so the algebraic moment checks do not require approximate exponentials. These are exact finite fixture checks, not an analytic softmax proof. The full continuous derivative identities, weighted Cauchy-Schwarz, Taylor theorem application, stored-weight binding and fixed-point implementation are external mathematical/implementation premises at this stage. CertCenteredAttention.lean stages five algebraic lemmas: score increment, centered mass, variance range, curvature budget and lower-bound replacement. The native runner self-tests the exact RoPE adjoint identity and finite FP64 points for a nonconstant small softmax fixture; these floating point checks are diagnostics only.

## Native protocol

Same public hash-pinned 7M TRM checkpoint, BPD source, exposed board, first H-update last block, 49664-coordinate input and eight fixed labels. Ideal-real mathematical softmax, SiLU and RMS, exact FP32-decoded weights and stored RoPE, guarded binary64 integer-exact contraction backend. Grid 2^-30; paired radii 0, 7*2^-15, 15*2^-16, 2^-12, 9*2^-15, 5*2^-14, 3*2^-13, 2^-11. Compare DYN-15 baseline with the complete baseline plus bounded centered refinement; no changes to the baseline forward boxes, MLP expansion or original quadratic target. Report per-objective lower increments, count recovered, center/linear/bilinear widths, maximum score/value ranges, analytic remainder upper budgets, charged construction time and peak RSS. CPU one thread, 25 seconds per matched radius, 6 GiB single-process address-space limit (not a process-tree cgroup guarantee). Dependencies use separate budget; retain timeout/overflow/failed arms. Zero QPU and paid model APIs. No new native or Lean claim until hosted results. No deployed rounding proof, upstream H/L trajectory bound, puzzle correctness or independent board confirmation.

Decision rule: advance the native frontier only on a complete positive all-eight-label certificate. If centered transport does not recover the next radius, inspect whether the unresolved objectives are limited by softmax remainder, MLP remainder, or fixed objective budget before further refinements. Prioritize an upstream block linkage or independent board confirmation once local development improvements saturate.

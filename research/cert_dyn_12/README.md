# CERT-DYN-12: signed normalization and attention transport

Parent: DYN-11 PR #322 at 95b714bf218a8ef94ecf72cae7f8518658b1f83e. DYN-11 exact replay passed; first hosted kernel run failed on an absolute-value parsing issue in siluSecondExpression, with the other three declarations reporting the standard axioms. Fixed in 8f0db0e and 89e0c61. All eight native DYN-11 arms exhausted 25 s (exit 124), so no additional native radius was established. See run 47765930978 and artifact 16035464443. DYN-10 remains the verified 2^-17 all-eight-label native frontier, and 52 declarations are cumulatively kernel verified before DYN-11. Retained failed-arm and local microbenchmark receipt: research/cert_dyn_11/runtime_audit.json.

## DYN-11 computation repair

The exact split-limb arithmetic remains in use. The optional faster matrix product path uses CPU binary64 only after proving from integer absolute row/column sums that all operands, products and possible partial sums fit within 2^53-1. Large products split into the prior integer limbs, and optionally into bounded contraction chunks; otherwise fall back to checked int64. Integer conversion, finite/integer checks and point-product self-tests guard the implementation. This assumes the conventional IEEE binary64 dot-product backend (or fused multiply-add); it does not formalize the deployed BLAS kernel in Lean. The one local synthetic Torch 2.10 CPU benchmark gave exact parity on 32768 outputs, 64 independent Python BigInt checks, and did not demonstrate a speedup: int64 0.00547 s, binary64 including conversions 0.00591 s. The hosted backend is Torch 2.8; the repair must be measured there. Do not infer the timeout is solved merely from local parity. 

## Mathematical contract

Let y be the pre-first-RMS residual and h=y/sigma(y), where sigma(y)=sqrt(||y||²/d+epsilon)>0 and epsilon=1/100000. DYN-11 produces interval-enclosed constant C, signed gradient g at exact grid midpoint h0 and nonnegative remainder upper bound R_MLP. Choose an exact grid lower offset b<=C-g·h0-R_MLP. Then M(h)>=b+g·h, and sigma(y) M(h)>=b sigma(y)+g·y.

Set y0 to the exact grid midpoint of the pre-RMS interval, delta=y-y0, sigma0=sigma(y0), c=y0·delta/d and r=||delta||²/d. Algebra gives
  2*sigma0*(sigma(y)-sigma0) - 2*c = r - (sigma(y)-sigma0)^2.
By the reverse triangle inequality on the augmented vector (y/sqrt(d),sqrt(epsilon)), the right side lies in [0,r]. Thus
  sigma(y)=sigma0+y0·delta/(d*sigma0)+R_sigma,
  0<=R_sigma<=r/(2*sigma0).
Compute sigma0 endpoints and derivative coefficients with exact integer squared comparisons and directed division. Bound the remainder upward by the sum of squared coordinate radii. The surrogate has center b*sigma0+g·y0, signed coefficient g+b*y0/(d*sigma0) on delta, and one-sided term b*R_sigma. A strictly positive lower bound proves a positive original margin. The surrogate's upper endpoint is NOT an upper bound on the original margin. Margin widths before/after scaling are not directly comparable.

Transport the signed query-specific coefficient through y=x_selected+attention. For each head, compose its output projection with the coefficient, enclose projected values for every input token, and solve the box-constrained probability simplex with the exact DYN-08 cutoff witness. Each query/head has its own objective rows. Sum the independently bounded head terms and the signed residual (x_selected-y0). Intersect this with the directly enclosed linear objective over delta. The result preserves shared attention weights across value coordinates, but relaxes the remaining dependencies across queries, heads, probabilities, values and residual. Only sign decisions are combined with previous certificates.

norm_transport_audit.mjs checks 128 deliberately constructed augmented-Euclidean norm radial-cancellation cases. All tighten, with aggregate old/new interval width ratio 77.1838319; all 4608 signed objective and remainder lattice checks pass. Both methods provide a positive lower bound in 64 cases, so no new positive decisions on this synthetic family. Each case also has a zero-displacement witness against a negative remainder upper bound. These are exact squared-comparison finite checks, not native evidence. CertNormTransport.lean stages five algebraic lemmas for the scaled remainder, positive denominator and sign-aware transport; the analytic reverse-triangle premise and full model implementation are not kernel formalized.

## Matched native protocol

Same public checkpoint, source, board, first H-update last block and eight fixed output cells; 49664 input coordinates, exact FP32-decoded weights and stored RoPE, ideal-real softmax/SiLU/RMS, grid 2^-30. Radii 0,2^-18,2^-17,2^-16,2^-15,2^-14,2^-13,2^-12. Compare the accelerated DYN-11 Taylor certificate with its union with the DYN-12 transported surrogate. Record certified counts, scaled surrogate lower bounds, linear interval widths, remainder budgets, backend counters, CPU time and peak RSS. All previous sufficient certificates remain available. Single CPU thread, each matched radius process 6 GiB address-space cap and 25 s timeout. Timeouts/overflow are censored, never passes. Full recurrence, deployed FP32 roundoff, task correctness and fresh-board generalization remain outside the claim. QPU and paid model API use zero.

The immediate gate is obtaining a completed native Taylor receipt with charged runtime, then determining whether the additional normalization and attention transport justifies its cost. Do not advance the native radius on the synthetic results.

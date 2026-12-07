# CERT-DYN-11: first-order signed MLP margin with a Taylor remainder

Parent: CERT-DYN-10, PR #322, d477a2a8a74a97c190ad661c4ff4b47fde75f9c4. Run 47765053608 passed exact reference, native execution and kernel replay, bringing the cumulative audited declaration count to 52. All eight selected labels certify through the tested coordinate radius 2^-17, eightfold relative to DYN-09 and 128-fold relative to DYN-06. At 2^-17 the smallest fused margin was 5114488 / 2^30 (about 0.004763), with arithmetic time 1.0097 s. At 2^-16 there were 7/8 and 2^-14 1/8. Retained source-pinned stdout summary: research/cert_dyn_10/native_summary.json; full per-cell receipt in artifact 16036021347.

## Analytic contract

Use the existing final-block enclosure and signed digit row difference w. Let the post-attention state box be h, with exact grid midpoint h0 and delta h=h-h0; g=G h, u=U h, with g0=G h0 and u0=U h0. The pre-RMS margin is w h + C a, C=w D, a=f(g)*u, where f is SiLU and multiplication is elementwise. Coefficients and constants are independently enclosed with the existing outward integer products.

Write f(g)=f0+fp*delta g+R. The exact identity is

    f(g)u = f0*u0 + fp*u0*delta g + f0*delta u + fp*delta g*delta u + R*u.

The first-order row on delta h is w + (C elementwise (fp*u0)) G + (C elementwise f0) U. Its signed coefficients preserve common h dependence. The constant is w h0 + C (f0*u0). For s=sigmoid(x), s'=s(1-s) and s''=s(1-s)(1-2s). Since 0<s<1, |s'|,|s''|<=1/4. Thus f''(x)=2s'+x*s'' and |f''(x)|<=1/2+|x|/4. On the segment from g0 to g, if M>=max|g| including g0, the scalar Taylor remainder is bounded by (1/4+M/8)|delta g|^2. The product remainder is therefore bounded by |fp||delta g||delta u|+(1/4+M/8)|delta g|^2|u|. Multiply by |C| and sum to enclose the objective remainder. All bound arithmetic uses exact grid operations with upward rounding. The h midpoint and actual h both belong to the box, and its convexity contains the entire segment. Weight intervals can be relaxed independently throughout without compromising inclusion. Use a positive lower bound on this pre-RMS objective as an additional sufficient digit-ordering test, retaining earlier certificates.

taylor_audit.mjs uses a quadratic-gate polynomial surrogate with exact integer coefficients, deliberately cancellation-heavy. Of 128 cases, 127 tighten under intersection of the previous box and Taylor enclosures, aggregate width ratio 5.96486897 (83.23% reduction). 12690 finite lattice points and algebraic remainder identities checked; 16 attained scalar remainder controls reject a one-unit understatement. The analytic bound is distinct from the finite point checks; this suite does not exercise the native SiLU function. CertTaylor.lean stages four algebraic curvature and remainder lemmas. The analytic differentiability/Taylor theorem application, actual SiLU identities, integer code, and complete model semantics are not fully kernel formalized.

## Native matched comparison

Same public hash-pinned checkpoint, source, board, first H-update last block, 49664 input coordinates and eight selected labels. Grid 2^-30; radii 0, 2^-19, 2^-18, 2^-17, 2^-16, 2^-15, 2^-14, 2^-13. Compare DYN-10 fused readout against its union with the new Taylor certificate. Record minimum signed pre-RMS margin, certificate counts, Taylor width, remainder and linear widths, runtime and peak RSS. Preserve timeouts and failures. Single-thread CPU process, 6 GiB address-space limit, 25 seconds per paired arm. Exact FP32-decoded weights and stored RoPE constants; ideal real attention, softmax, SiLU and RMS. No rounding, upstream H/L trajectory, puzzle correctness or fresh-root claims. No QPU or paid API use.

The new native result and proof audit require hosted execution. A large remainder may erase the first-order gain at wider radii, and runtime must be charged rather than assuming certificate transport is free.

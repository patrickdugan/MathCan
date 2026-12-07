# CERT-DYN-20: polarized first-block gated-activation enclosure

Stacked on MathCan draft PR #339 at 6f602617209d4bb11212f99385b727fcfc034c82. Parent hosted run 47800086672 passed exact, native and kernel jobs, and the three new algebraic declarations passed the permitted-axiom audit. The cumulative audited inventory is 92 declarations. Native receipt provenance (job 146563586081, artifact 16051705948) is retained in parent_native_summary.json, including the censored arm.

## Verified two-block frontier and measured bottleneck

DYN-19 extended the complete all-eight-label two-block radius from 2^-24 to 3*2^-25, using the 36-bit upstream grid and the centered final checker. At common-grid radius 96*2^-30, the DYN-15 baseline certified 7/8 and DYN-19 certified 8/8; one centered objective recovered its sign and no additional quadratic corrections were needed. At 128*2^-30=2^-23, the baseline and centered-only counts were 2/8, and the six extra quadratic corrections recovered all six targeted objective signs for a final count of 6/8. Their arithmetic cost was 2.3382 s; complete paired arithmetic time 22.1429 s and first-block regridded output width 0.0014409367. At 160*2^-30 the candidate certified 4/8, and at 256*2^-30 zero. The 192*2^-30 arm timed out (exit 124); retain its partial receipt, including 2/8 candidate labels, but do not count it as complete. Seven arms completed within the process cap. The successful radius is conditional on the first block input of one exposed final H update, with ideal-real operators; no earlier recurrence or deployed rounding claim. Forward interval dependence and CPU budget both limit wider radii.

## Gated activation derivation

For each first-block query, enclose the post-attention RMS output h by the same directed interval as DYN-18. For each MLP coordinate let g=G h, u=U h, f=SiLU and a=f(g)u. Choose the exact grid midpoint h0 and displacement d=h-h0. Define g0=G h0, u0=U h0, dg=G d, du=U d. The first-order product expansion is

    f(g)u = f(g0)u0 + A dg + B du + R,
    A=f'(g0)u0, B=f(g0).

The two linear terms share d. The exact identity

    A dg + B du = ((A+B)/2)(dg+du) + ((A-B)/2)(dg-du)

permits a second linear enclosure obtained by precomposing G+U and G-U before enclosing d. This can retain signed cancellation that independent dg and du intervals discard. Intersect with the original linear interval A dg+B du. All midpoint coefficients and weight operations use outward integer arithmetic; the coefficients can be enclosed independently even though they depend on h0 and weights. The joint deviation projection uses a single concatenated [G,U,G+U,G-U] map, computed once from fixed stored weight intervals and applied in the existing eight-query chunks.

For sigmoid s, f'(g0)=s+g0*s*(1-s); enclose it and f(g0) with the existing wider-grid directed sigmoid. DYN-13's global |f''|<=1/2 implies |R_f|<=dg^2/4 over the segment. The product remainder identity is R=f'(g0)*dg*du+R_f*u. Bound its magnitude by

    |f'(g0)| |dg| |du| + |dg|^2 |u| / 4.

Use the original directed up interval for the actual endpoint u; round both nonnegative products and the quarter factor upward. The analytic SiLU derivative and Taylor premises remain external to the Lean proofs. First intersect the ordinary first-order enclosure (with independent linear terms and this remainder budget) with the original DYN-18 naive SiLU times up interval. Then intersect with the polarized first-order enclosure. Each intersection must be nonempty. Thus the activation result cannot be wider than the old activation enclosure. Subsequent interval rounding and independent downstream certificate decisions may not have strict monotonicity; measure the actual propagated widths and signs.

Continue the unchanged down-projection, residual and coordinate-aware RMS. All 97 queries retain all keys, all 49664 intermediate coordinates are included, and the resulting 36-bit image is regridded outward to the exact 30-bit downstream interface. No hidden-token omission, learned weight modification or approximate model execution in the bounds. Per-chunk diagnostics separate naive product, ordinary Taylor, and additional polarization reductions, including aggregate width sums, strict coordinate counts and maximum remainder.

## Exact reference and Lean

polarized_audit.mjs ran 128 deterministic signed quadratic-gate surrogate fixtures; 105/128 improved the independent first-order linear and final product enclosure widths, with old/new aggregate product width ratio 1.22800793555 (18.57% reduction). All 11520 finite-lattice enclosure and polarization identity checks passed. Sixteen constructed exact cancellation controls attained zero linear functional and reject one-unit inward shifts of either endpoint. These surrogate fixtures include affine center values and deliberate cancellation; they are not native SiLU or native radius evidence. The hosted runner also contains a small nonzero SiLU FP64 point diagnostic, and an exact equal-row cancellation check; point diagnostics are not soundness proofs. CertPolarizedGate.lean stages three algebraic lemmas for polarization, the exact product remainder, and a conditional symmetric curvature budget. Full neural implementation, analytic derivative identities and the guarded binary64 integer-exact backend remain external to Lean.

## Matched protocol and resource gate

Twelve independent processes: 36-bit upstream precision, common-grid radii 0,96,128,160,192,256, each with original WideGrid and PolarizedWideGrid. Compare method pairs on the exact same declared 30-bit input box, lifted exactly to 36 bits; record its hash, actual propagated image hash and widths. Both methods use the complete DYN-19 BudgetGrid final checker (original quadratic correction, up to four centered objectives, up to six extra distinct quadratic corrections). The earlier redundant DYN-15 downstream evaluation and fixed-target readout are omitted from both arms to fit the same cap; fixed-target containment remains diagnostic. Unlike DYN-19, upstream variants must be constructed separately, so paired runtime is the sum of the two separately capped process times. No cap increase. CPU one thread, 25 s per process including model load and self-tests, 6 GiB single-process address-space limit, dependency builds separate. Preserve stage receipts and distinguish complete certificates, timeout and overflow. Report actual complete all-eight-label radius; timeouts do not advance it.

The protocol uses the same exposed board, captured first H-update input, fixed eight labels, ideal-real decoded FP32 weights and stored RoPE. No earlier H/L trajectory, deployed FP32 rounding, independent board, or puzzle correctness claim. Zero QPU and paid model API use. The design tests whether inexpensive shared-deviation bounds can reduce the first-block precision-independent widening. If the measured gain is insufficient, move to direct upstream directional transport or fresh-board confirmation before more local development refinements.

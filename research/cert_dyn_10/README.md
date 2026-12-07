# CERT-DYN-10: fused MLP and signed digit readout

Parent: CERT-DYN-09, MathCan PR #322, ef869fa5841c36258f0b24ec15aec4e18686018c. The repaired DYN-08 run 47764260039 and DYN-09 run 47764260199 passed exact replay, native execution and kernel audits. The cumulative audited proof inventory is 48 declarations. All 8 selected digit labels certify at coordinate-box radius 2^-21 with ordinary simplex and 2^-20 with signed projection. At 2^-18 signed projection certified 7/8 versus 3/8 ordinary simplex. All 4096 attention projection coordinates tightened; at radius 2^-20 maximum output-projection width decreased from 0.00027346145 to 0.00016643014. Native arithmetic times were 0.6045 s and 0.8661 s. The two successful native summaries and their artifact IDs are retained in research/cert_dyn_08/native_summary.json and research/cert_dyn_09/native_summary.json.

## Exact contract

The last block forms z=h+Da, with a=SiLU(gate(h))*up(h), and applies a strictly positive shared final RMS scale before the bias-free digit head. For a winning digit w and alternative j let delta be the difference of the two head rows. The pre-final-RMS margin is exactly

    delta z = delta h + (delta D) a.

Compose delta D before applying the activation intervals. This avoids repeating uncertainty across hidden coordinates and retains signed cancellation. Residual and activation boxes are relaxed independently, which is sound even when their underlying values are dependent. All coefficients are enclosed by existing outward integer interval operations. Positive pre-RMS margin suffices for post-RMS strict ordering. Combine with the previous sound margin tests by logical OR; do not compare margin magnitudes across different positive RMS scales as if they were the same quantity.

readout_audit.mjs checks 128 deliberately cancellation-heavy rational fixtures against exhaustive corner extrema (56768 corners), with exact fused identities and nested bounds. All 128 tighten, aggregate ordinary/new width ratio 1.8695103523 (46.51% reduction), 256 inward endpoint changes violate exact extrema, and all 16 exact cancellation controls collapse to zero. This finite fixture family is an engineering test, not a representative native distribution. CertReadout.lean stages four finite-sum and order lemmas; full implementation soundness, analytic transcendental enclosures and deployed floating-point semantics are not kernel verified.

## Native protocol

Same public checkpoint hash, source commit, exposed board, first H-update last block, 49664-coordinate input and first eight output cells as DYN-09. Exact decoded FP32 weights and stored RoPE buffers, ideal-real softmax/SiLU/RMS. Grid 2^-30, radii 0, 2^-21, 2^-20, 2^-19, 2^-18, 2^-17, 2^-16, 2^-14. Compare the DYN-09 projected-simplex method with exactly that method plus the fused pre-RMS readout bound; capture h and a from the last two MLP projections and verify expected shapes. Record separate/paired/pre-RMS/fused margin counts, per-cell bounds, interval widths, observed FP32 center inclusion, runtime and peak RSS. Each radius is one single-thread CPU process under 6 GiB address-space cap and 25s timeout. Retain timeout, overflow and failed arms. Full H/L trajectory certification, region-level contraction, fresh board generalization, puzzle correctness and FP32 roundoff remain open. No QPU or paid model API use.

The next extension can carry signed affine objectives through the gate/up multiplication using a certified bilinear or local Taylor enclosure. This requires a separate analytic remainder proof and evaluation of the extra coefficient transport cost.

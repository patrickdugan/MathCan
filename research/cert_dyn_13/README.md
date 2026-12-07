# CERT-DYN-13: signed local SiLU curvature

Stacked on MathCan PR #322 at c56af5f12a22a2d0465910f43a0b7f6f256a5276. Separate PR/workflow intentionally isolates this experiment so unchanged earlier tranches need not be rerun merely because of cumulative PR path filters.

## Verified parent results

DYN-11 run 47767463512 and DYN-12 run 47767463689 passed all three jobs: exact replay, native execution and kernel/axiom audit. There are 61 cumulative audited declarations (52 through DYN-10, 4 from DYN-11, 5 from DYN-12). The parent native summary objects and artifact provenance are retained in parent_cert-dyn-11-native-v1.json and parent_cert-dyn-12-native-v1.json.

| Coordinate radius | DYN-10 fused MLP | DYN-11 Taylor | DYN-12 transport |
|---:|---:|---:|---:|
| 2^-16 | 7 | 8 | 8 |
| 2^-15 | 3 | 7 | 8 |
| 2^-14 | 1 | 7 | 8 |
| 2^-13 | 1 | 3 | 7 |
| 2^-12 | not in original sweep | 1 | 3 |

The DYN-11 2^-16 certificate had minimum Taylor margin 366758275 / 2^30, arithmetic time 1.846 s, maximum remainder 0.009914. The DYN-12 2^-14 certificate had minimum scaled surrogate lower bound 387927494 / 2^30 (about 0.3613), arithmetic time 1.735 s; ordinary linear objective width 2.07957, transported width 0.555571, 64/64 objective widths tightened. The DYN-11 earlier all-timeout run remains retained in runtime_audit.json. The guarded binary64 backend completed all repaired arms without recorded integer fallback; the earlier local benchmark and hosted timings are not a controlled backend speedup experiment. At 2^-13 the DYN-12 maximum MLP symmetric remainder is 0.650235, much larger than the maximum norm remainder 0.00002635. This motivates the signed curvature change. The all-eight radius is now 1024 times DYN-06's 2^-24 radius, on the same exposed board and last-block input, under the ideal-real arithmetic model.

## Mathematical contract

For the real sigmoid s=sigma(g), t=s(1-s) and f=SiLU, f''(g)=t*(2+g*(1-2s)). The factor t=1/4-(s-1/2)^2 lies in [0,1/4]; g*(1-2s)<=0 by monotonicity and s(0)=1/2. Consequently f''<=1/2. For the lower bound t<=exp(-|g|) and |1-2s|<=1 imply f''>=-|g|exp(-|g|)>=-1/2, using exp(x)>=1+x+x²/2>=2x for x>=0. The analytic sigmoid identities and Taylor theorem application are external mathematical premises, not fully kernel formalized.

For each gate interval, enclose s with the directed exponential checker. Use the square identity to retain correlation in t. Enclose the signed bracket, clamp the nonpositive term and intersect the resulting curvature interval with [-1/2,1/2]. These intersections are checked nonempty. If f'' belongs to [l,u] over the whole segment and |delta g|<=A, Taylor's theorem gives R_f in [min(0,l A²/2),max(0,u A²/2)]. For the gated product f(g)*up, the exact residual is f'(g0)*delta g*delta up + R_f*up. Preserve this signed interval, then enclose its signed weighted sum using the fused readout coefficient C. Intersect with the old symmetric remainder [-R_MLP,R_MLP]. Use its lower endpoint instead of -R_MLP when building the DYN-12 affine lower surrogate. The upper endpoint of the transported surrogate still does not upper-bound the true margin.

The synthetic audit uses signed quadratic gates, 128 deterministic fixtures and 13320 exact finite-lattice remainder checks. All 128 remainder intervals tighten (117 lower endpoints, 118 upper endpoints); width ratio old/new 1.213715 (17.61% reduction). Thirty-two attained scalar remainder endpoints demonstrate rejection of one-unit inward mutations. Finite lattice checks are independent numerical checks, not proofs of the analytic SiLU premise. CertSignedCurvature.lean stages five algebraic lemmas for the global cap under explicit decay/sign hypotheses and signed remainder endpoints.

## Native matched protocol

Use the same checkpoint, public source, exposed board, first H-update last block and eight fixed output cells as DYN-12. Grid 2^-30, radii 0,2^-14,3*2^-15,2^-13,3*2^-14,2^-12,2^-11,2^-10. Compare DYN-12 transport with signed-curvature transport, both retaining prior sufficient tests and the guarded integer-exact binary64 backend. Report all-label count, per-cell strict lower signs, signed remainder endpoints, curvature sign counts, baseline and improved objective widths, backend counters, charged runtime and peak RSS. Each arm is one CPU thread, 6 GiB address-space cap and 25 s timeout. Preserve failed or censored arms; no native claim before the hosted receipt. This is still a conditional ideal-real certificate for the last-block input coordinate box. Upstream recurrent states, deployed FP32 arithmetic, task correctness and fresh-board confirmation remain outside the claim. QPU and paid model API usage zero.

# MCR-11: low-rank factorization, local singularity and gauge geometry

2026-12-07. Independent derivations and synthetic finite tasks for the MathCan reasoner corpus. Classical context: M. Aoyagi and S. Watanabe, "Stochastic complexities of reduced rank regression in Bayesian estimation," Neural Networks 18 (2005), 924–933, DOI 10.1016/j.neunet.2005.03.014 (https://pubmed.ncbi.nlm.nih.gov/15993036/). Reduced-rank learning coefficients are established literature. We supply a local Schur-chart derivation and finite arithmetic controls, not a novelty claim or a reconstruction of the full published RLCT formula. No upstream Resolution Lean source is used.

## Differential and gauge theorem

For A in R^(m x r), B in R^(r x n), let a=rank A, b=rank B. For F(A,B)=AB, DF(U,V)=UB+AV. The first summand ranges over matrices whose rows belong to row(B), dimension mb. The second ranges over matrices whose columns belong to col(A), dimension an. Their intersection has dimension ab: choose bases in the ambient row and column spaces adapted to these subspaces; only an a-by-b rectangle can be nonzero. Thus rank DF=mb+an-ab over any field. At an exact real target AB=M, the Hessian of ||AB-M||_F² is 2 J^T J, with rank rank J over R. Finite-field rank(J^T J) can differ; the oracle checks rank J itself.

The GL_r action (A,B)->(AG,G^(-1)B) preserves F. Its tangent map X->(AX,-XB) has kernel consisting of maps X that vanish on im B and have image in ker A, dimension (r-b)(r-a). Its image has dimension r(a+b)-ab, and lies in ker DF. The excess nullity over gauge tangent dimension is (m-a)(r-b)+(n-b)(r-a), by subtracting dimensions. This is a linearized dimension, not a statement that every null direction is integrable or that the quotient is smooth. For full latent rank a=b=r, the excess is zero.

## Exact local Schur reduction at a zero product

Suppose A0 B0=0, a=rank A0, b=rank B0. Then a+b<=r. Constant invertible changes of bases in input, output and latent spaces put A0 into an a-by-a identity block in the first a rows/columns, and B0 into a b-by-b identity in the next b latent rows and first b output-index columns. This follows by choosing a basis of im B0 inside ker A0 and a complementary basis for A0's nonzero directions, then adapting the ambient bases. Fixed invertible ambient maps preserve local Frobenius-norm comparability and locally bounded positive densities.

Put h=r-a, k=r-a-b, m'=m-a, n'=n-b. Near this point write
A=[P Q; R S], B=[U; V], with P square a-by-a invertible. Define C=PU+QV and D=S-RP^(-1)Q. Then AB=[C; RP^(-1)C+DV]. Replacing U,S by C,D is a local analytic diffeomorphism, with inverse U=P^(-1)(C-QV), S=D+RP^(-1)Q.

Split V=[V11 V12; V21 V22] with V11 invertible b-by-b, D=[D1 D2]. Define E=D1 V11+D2 V21 and W=V22-V21 V11^(-1)V12. Then DV=[E, E V11^(-1)V12+D2 W]. Replacing D1,V22 by E,W has explicit analytic inverse D1=(E-D2 V21)V11^(-1), V22=W+V21 V11^(-1)V12. Empty blocks for a=0 or b=0 mean the unique zero-dimensional matrices. Both changes fix the free pivot coordinates. At the canonical base C,E,D2,W are zero. All chart maps and inverses have bounded Jacobian and nonvanishing determinant in a sufficiently small neighborhood of the base.

Left and right block shears and their inverses are uniformly bounded near the base. Therefore the real zero-target loss is locally comparable, above and below by positive constants, to
||C||²+||E||²+||D2 W||².
There are L=an+(m-a)b regular scalar squares, and an independent smaller matrix product D2 (m' x k) times W (k x n'). Free chart coordinates contribute bounded positive volume factors. This reduction works for every zero-product stratum and every k; we evaluate thresholds only for the following covered residuals.

## Local real convergence threshold and divergence order

Let Z(s)=integral K^(-s) over a sufficiently small full neighborhood of the selected base, with density bounded above and below by positive constants. If k=0 or m'=0 or n'=0 the residual vanishes identically, leaving a regular quadratic with L>0; threshold lambda=L/2 and real divergence order 1. If k=1 and m',n'>0, the residual equals ||u||²||v||². Direct polar integration of its negative power separates into radial factors with thresholds m'/2 and n'/2. Equivalently its heat integral over fixed small product balls is comparable to t^(-min(m',n')/2)(log t)^delta for t large, delta=1 when m'=n' and 0 otherwise. For completeness: integrate the v ball first, obtaining a factor comparable to min(1,(t*r_u²)^(-n'/2)); split the u radius at t^(-1/2). The outer radial power is r_u^(m'-1-n'); equal dimensions give a logarithm, and the unequal cases are dominated by the appropriate endpoint. The regular squares contribute t^(-L/2) independently on product neighborhoods. Comparability of losses, densities and domains between nested product neighborhoods preserves these bounds. The Mellin integral K^(-s)=Gamma(s)^(-1) integral_0^infinity t^(s-1) exp(-tK) dt for s>0 then gives lambda=(L+min(m',n'))/2 and divergence order 1+delta. For s<=0 local boundedness suffices. Here divergence order means upper and lower positive multiples of (lambda-s)^(-order), not a proof of complex meromorphic continuation.

For k>=2 with both residual dimensions nonzero we leave the local threshold unspecified; full residual matrix-product resolution or a separately reviewed classical formula is required. We do not infer learning coefficients for native transformers or singular statistical models without their model-specific loss comparison and prior/density assumptions.

### Rank-one controls

At the double-zero rank-one point lambda=min(m,n)/2 and order two exactly when m=n. At A nonzero B=0, lambda=n/2; at A=0 B nonzero, lambda=m/2. For a nonzero rank-one target, both ranks are one in a neighborhood, DF has constant rank m+n-1, and the constant-rank theorem gives a local coordinate model with m+n-1 regular squares and one free scaling coordinate. Threshold=(m+n-1)/2, order one. This concerns exact fits to nonzero rank-one targets and positive local densities.

### Cross-domain application

The gauge tangent and excess-nullity formulas give exact controls for intervention studies: compare a gauge direction with a transverse first-order null direction, and include second-order mixed terms U V. At zero target and double-zero factors, all directions are first-order null but the quartic loss remains informative. At general zero-product strata, the Schur residual separates regular curvature from unresolved singular directions. These synthetic tasks motivate BPD/LoRA and recurrent models; no native model experiment was run.

## Evidence contract

The deterministic Node generator checks exact arithmetic in F_101, including zero-dimensional blocks, random invertible coordinate/gauge changes, derivative rank, gauge-map rank and kernel inclusion, the complete bilinear Taylor expansion, forward/inverse Schur coordinates, and both block product identities. It enumerates all a,b with a+b<=r for m,n=1..4, r=1..3 and adds 64 nonzero rank-one controls (m,n=1..8). Finite-field identities test the arithmetic implementation, not real analytic inequalities or local densities. Formula targets are derived from the written arguments; unresolved residuals are explicitly null. No record is Lean-verified or admitted to training. All records remain raw, unpartitioned and ineligible for evaluation; equivalent transposes and nearby rank/dimension templates require family-level grouping before splits.

Replay: node research/resolution_transfer/mcr11/generate.mjs > /tmp/mcr11.jsonl 2> /tmp/mcr11.json. Compare to the archived raw_fixtures.jsonl and receipt.json. No GPU or external numerical package used.

## Lean status

Six candidate scalar and dimension-arithmetic lemmas are in Factorization.lean; they do not formalize general matrix ranks or analytic learning coefficients. Prior MCR-09/10 cocycle CI run 47749188717 failed on triangleGauge and pathGauge proof elaboration. The patch c817464747e76217bbab5c4310df04a060492d1c corrected simplification and the induction rewrite. Both hosted checks passed (dedicated run 47750577901); all 31 prior declarations compile, ten axiom-free and 21 using standard Lean axioms. This tranche awaits its own CI.

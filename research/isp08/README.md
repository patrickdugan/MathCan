# ISP-08: quantitative finite Reach and Split

This package computes polynomial coefficient costs and positive finite reach
margins. It also chooses the smallest integer in a declared multiplier family
that meets a requested strict Split error bound. Python uses exact fractions;
Lean checks the coefficient-recovery and threshold arithmetic.

```bash
python -m unittest tests.test_isp08 -v
timeout 30s python -m research.isp08.run --output runs/isp08
python research/isp08/check_lean.py --lean lean --output runs/isp08/lean_receipt.json
```

The repository pins Lean 4.35.0. The checker rejects another version and audits
the axioms of all eleven declarations. Its only allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`. A separate targeted workflow runs these
checks. The Python runner caps address space at 1 GiB and CPU time at 20 seconds
through Unix resource limits. Outputs must use a new or empty directory.

## Results and ownership

| Object | Evidence supplied |
| --- | --- |
| Fixed cyclic seed in a rational weighted shift | Exact Krylov inverse replay; sharp infinity-norm coefficient cost |
| Seeds with a lower bound on their first coordinate | Written finite Neumann-series proof; exhaustive small rational checks |
| Pinned 30D ISP-01 seed | Quantitative determinant consequence, conditional on the pinned matrix certificate |
| d=3 Split multiplier family | Exact low-degree congruence and smallest strict-error parameter |
| Diagonal recovery and integer threshold | Eleven Lean kernel-checked declarations |

The fixed CPU run covers nine weighted-shift cases, one seed with several
nonzero coordinates, and three Split tolerances. The tests also compare the
specialized forward substitution with MathCan's existing Gauss-Jordan routine
in `research.chitraverse.hodge_arbitrage._solve_exact`.

## Fixed-seed reach radius

Let `T e_i=w_i e_(i+1)`, with `0<w_i≤1`, and define

\[
p_0=1,\qquad p_k=\prod_{i=0}^{k-1}w_i.
\]

At the seed `e0`, the Krylov matrix is `K=diag(p_0,...,p_(n-1))`.
Every target `y` has the unique coefficients `c_k=y_k/p_k`. Consequently

\[
\sup_{\|y\|_\infty\le1}\|K^{-1}y\|_\infty
=\frac1{\min_k p_k},\qquad
\{\|y\|_\infty\le\min_k p_k\}\subseteq K\{\|c\|_\infty\le1\}.
\]

The radius is sharp. A target supported on the smallest diagonal entry attains
the coefficient cost. Lean proves recovery and uniqueness for any finite
nonzero diagonal. Python builds the Krylov matrix through repeated operator
application and checks both inverse products exactly.

For a general fixed cyclic seed, the inverse infinity norm is the maximum
absolute row sum. The implementation also returns a sign-vector target that
attains that row sum. The Euclidean bound

\[
\sigma_{\min}(K)^2\ge
\frac1{\|K^{-1}\|_1\|K^{-1}\|_\infty}
\]

follows from the standard induced-norm inequality
`||A||₂²≤||A||₁||A||∞`. Squared radii stay rational. Each budget check evaluates
the resulting polynomial independently. The coefficient budget in this package
is **linfinity**, matching ISP-01; Compactification-Theory ISP-06 uses **l1**.

## A uniform bound on a stated seed family

Assume `|x0|≥eta>0` and `|xi|≤M` for every `i>0`. Write `p*=min p_i` and

\[
\beta=\frac{(n-1)M}{\eta p_*},\qquad
r=\frac{\eta p_*}{\sum_{j=0}^{n-1}\beta^j}.
\]

Then every such seed can reach every target in the infinity-norm ball of
radius `r` with coefficient infinity norm at most one.

To prove this, the Krylov matrix has entries
`K_(i,j)=p_i x_(i-j)/p_(i-j)` for `i≥j`. Factor it as `D L`, where `D=diag(p_i)`
and `L` is lower triangular Toeplitz with diagonal `x0`. Write
`L=x0(I+N)`. The matrix `N` is strictly lower triangular, so `N^n=0` and
`(I+N)^-1=sum_(j=0)^(n-1)(-N)^j`. The infinity norm of `N` is bounded by `beta`.
Submultiplicativity gives

\[
\|K^{-1}\|_\infty\le
\frac1{\eta p_*}\sum_{j=0}^{n-1}\beta^j=\frac1r.
\]

The assumptions identify a restricted family. A zero first coordinate or a
missing bridge can make the Krylov matrix singular, and the API rejects full
reach in those cases. This statement does not compute the manuscript's uniform
constant over all of its admissible pairs.

## A computable margin for the 30D paper seed

[DataGoblin ISP-01][isp01] verified the finite matrix identities

\[
\det K=2^{-165}21^{-135},\qquad \|S\|_2\le20/21,\qquad
K=[e,Se,\ldots,S^{29}e],\quad\|e\|_2=1.
\]

The determinant is nonzero, so a positive coefficient-to-target radius can be
made explicit. Set

\[
F^2=\sum_{k=0}^{29}(20/21)^{2k},\qquad
\mu_0^2=(2^{-165}21^{-135})^2(29/F^2)^{29}.
\]

Then `sigma_min(K)²≥mu0²`. To see this, multiply the squared singular values to
obtain `|det K|²`. The product of the other 29 squared singular values is at
most `(F²/29)^29` by AM-GM and the Frobenius bound. Rearranging proves the claim.
Thus every target of Euclidean norm at most `mu0` has polynomial coefficients
of Euclidean norm at most one at this fixed seed.

The bound is conservative and is recorded as an exact positive fraction. The
reported decimal logarithm is a display value. Its hypotheses remain linked to
the immutable ISP-01 source commit, so this routine does not claim to reproduce
the 30D matrices or the infinite-dimensional proof. The manuscript's distinct
all-admissible-pairs Reach constant remains uncomputed.

## Split accuracy and dimension

For `t=(1/2)J3`, take `tau=1/(2m)` and `P=4m²` imaginary multiplier pairs.
The endpoints are `-1,+1`; each interior pair is `+i tau,-i tau`. Then

\[
(1-z^2)(1+\tau^2z^2)^P\equiv1\pmod {z^3}
\]

because `P tau²=1`. There are `D=8m²+2` copies and the full dimension is
`Q=3D=24m²+6`. The source's bound `24 L(t) tau`, with `L(t)=4`, becomes `48/m`.
For a requested strict error `delta=p/q>0`, the least integer is

\[
m=\lfloor48q/p\rfloor+1.
\]

Lean proves both sufficiency and minimality after positive-denominator cross
multiplication. The implementation checks the multiplier congruence exactly.
The norm-error implication is imported from the pinned manuscript's Split
argument; this package does not build the corresponding large matrices.

| Strict error | Smallest m | Copies D | Dimension Q |
| --- | ---: | ---: | ---: |
| 1 | 49 | 19,210 | 57,630 |
| 1/2 | 97 | 75,274 | 225,822 |
| 1/10 | 481 | 1,850,890 | 5,552,670 |

At the first setting, a single dense complex128 matrix would occupy
53,139,470,400 bytes. The arithmetic certificate avoids that allocation. The
table supplies a cost estimate for this explicit multiplier family, and no
claim of optimal dimension across all constructions is made.

## Sources

The motivating theorem and Split estimate come from the [pinned Anthropic
manuscript][paper]. The explicit multiplier family and 30D determinant belong
to [ISP-01][isp01]. The finite norm estimates and restricted-seed-family proof
are derived in this note. See `check_lean.py` for the exact list of kernel
statements; the analytic singular-value and Neumann norm arguments remain
written proofs with exact finite computational checks.

[paper]: https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex
[isp01]: https://github.com/MoralityLabAI/DataGoblin/tree/193cf7250173fd48127e0894d722844ac5f8acb2/research/isp01

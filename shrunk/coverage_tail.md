# Coverage of random tuples and its maximum over independent trials

In each of $U$ independent trials, $m$ balls independently choose a uniform
bin among $B$ and a uniform tuple in $[t]^k$, independently of the bin.
Let $R_b$ be the load of bin $b$ and $S_{b,c}$ the set of values in its
$c$th coordinate. All five parameters are positive integers.

Write $\lambda=m/B$, $L=t^k$, $X_b=\prod_c (|S_{b,c}|/t)$ and $Y_b=L X_b$.
Then $Y_b$ counts the tuples covered in bin $b$ and $P=\sum_b Y_b/(BL)$.
We study $M_U=\max_{1\le u\le U} P_u$ at relative excess $\varepsilon\ge0$.
Suppress the trial index until taking the maximum. Unsubscripted expectations refer
to exactly $m$ balls. A subscript $\mathrm P$ identifies the model with independent
$\operatorname{Pois}(\lambda)$ occupancies.

Three distinctions matter for the result.

* The exact fixed-size variance includes a nonpositive covariance between different bins.
* Conditioning all bins to stay below a cutoff changes the marginal mean and variance. Both enter the conditional Bernstein bound.
* At fixed $k$, the Touchard polynomial is analytic in $\lambda$. The crossover in the coverage mean depends on $k$ and $t$ and can occur well below unit load.

## 1. Exact moments

### The finite alphabet correction

Let $a=1-1/t$ and $d=1-2/t$. Use $0^0=1$ throughout. Given $r$ balls,
let $D_r$ count the distinct symbols in one coordinate. For one specified
symbol the probability of presence is $h_r=1-a^r$. Two distinct specified
symbols are both present with probability $1-2a^r+d^r$ when $t\ge 2$.
Expanding $D_r^2$ in presence indicators gives

$$
g_r=\mathbb E[(D_r/t)^2]
=\frac{h_r}{t}+\left(1-\frac1t\right)(1-2a^r+d^r)
=1-(2-1/t)a^r+(1-1/t)d^r .
$$

For $t=1$ the pair term has zero weight. Independence of the coordinate
sequences conditional on $R_b=r$ gives the two **different** moments

$$
f_r=\mathbb E[X_b\mid r]=h_r^k,\qquad
w_r=\mathbb E[X_b^2\mid r]=g_r^k .
$$

Both vanish at $r=0$. Replacing $w_r$ by $f_r^2$ would discard the
conditional variation of the coupon counts.

### One-bin and two-bin generating functions

For a probability generating function $G$ define

$$
\begin{aligned}
c_i&=(-1)^i\binom{k}{i},\\
F(G)&=\sum_{i=0}^k c_i G(a^i),\\
W(G)&=\sum_{i+j\le k}\binom{k}{i}\binom{k-i}{j}
      (1/t-2)^i(1-1/t)^j G(a^i d^j).
\end{aligned}
$$

These expansions of $f_r$ and $w_r$ evaluate their expectations exactly.
For the original experiment and the Poissonized one, respectively, use

$$
G(z)=\left(1+\frac{z-1}{B}\right)^m,\qquad
G_{\mathrm P}(z)=\exp(\lambda(z-1)).
$$

The latter experiment places a Poisson number of balls of mean $m$ in total.
Conditioning that total to be $m$ recovers the original experiment. Write
$\mu=F(G)$, $\nu=W(G)$, $\mu_{\mathrm P}=F(G_{\mathrm P})$ and
$\nu_{\mathrm P}=W(G_{\mathrm P})$. For $B\ge 2$ define

$$
C=\sum_{i,j=0}^{k} c_i c_j
  \left(1+\frac{a^i+a^j-2}{B}\right)^m .
$$

Indeed, a single ball enters at most one of the two bins. Its bivariate
generating function is $1+(z_1+z_2-2)/B$. Given both loads, the two bins'
marks are independent, so $C=\mathbb E[X_1X_2]$.

$$
\boxed{\displaystyle
\mathbb E P=\mu,\quad
\operatorname{Var}P=\frac{\nu-\mu^2+(B-1)(C-\mu^2)}{B}.}
$$

For $B=1$ omit the entire cross term. The independent Poisson bins give

$$
\boxed{\displaystyle
\mathbb E_{\mathrm P} P=\mu_{\mathrm P},\qquad
\operatorname{Var}_{\mathrm P} P=\frac{\nu_{\mathrm P}-\mu_{\mathrm P}^2}{B}.}
$$

In particular the relative threshold in the question uses $\mu$. A Poisson
mean can lie on either side of the fixed-size mean because the conditional
mean $f_r$ can exhibit both increasing and decreasing increments.

## 2. Touchard bounds and sharpness

Use $\left\{\begin{smallmatrix}n\\j\end{smallmatrix}\right\}$ for a Stirling
number of the second kind and $(m)_j$ for a falling factorial. Put

$$
T_n(\lambda)=\sum_{j=0}^n \left\{\begin{matrix}n\\j\end{matrix}\right\}\lambda^j,\qquad
F_n=\sum_{j=0}^n \left\{\begin{matrix}n\\j\end{matrix}\right\}\frac{(m)_j}{B^j}.
$$

These are the raw moments of the Poisson and binomial loads. The factorial
moment identity follows by expanding $r^n$ according to the number of distinct
labels in an ordered $n$-tuple. Since $(m)_j\le m^j$, $F_n\le T_n(\lambda)$.
Below, $T_n$ denotes $T_n(\lambda)$.

The pathwise bound $X_b\le(\min(R_b,t)/t)^k$ gives

$$
\mu\le \mathbb E[(\min(R_b,t)/t)^k]\le \min(1,F_k/L)\le\min(1,T_k/L).
$$

The Poisson mean satisfies the same bound with $F_k$ replaced by $T_k$.
For either load law, write $A_n=\mathbb E R^n$ for its own raw moments.
The exact finite-$t$ losses in the first and second moments are the expectations
of $(R/t)^k-f_R$ and $(R/t)^{2k}-w_R$, respectively. They obey

$$
\begin{aligned}
0&\le A_k-L\mathbb E f_R
 \le \frac{k}{2t}(A_{k+1}-A_k),\\
0&\le A_{2k}-L^2\mathbb E w_R
 \le \frac{k}{t}(A_{2k+1}-A_{2k}).
\end{aligned}
$$

To see this, $r-t h_r$ is bounded by the expected number $\binom r2/t$
of equal pairs in one coordinate. Apply $x^n-y^n\le n x^{n-1}(x-y)$
for $0\le y\le x$, using $w_r\ge h_r^{2k}$ for the second bound.

### Variance bounds

The multinomial occupancies are negatively associated, and $f_r$ is
nondecreasing. Thus $C\le\mu^2$ and

$$
\operatorname{Var}P
\le\frac{\nu-\mu^2}{B}
\le\frac{\min(\mu,F_{2k}/L^2)-\mu^2}{B}
\le\frac{\min(\mu,T_{2k}/L^2)-\mu^2}{B}.
$$

There is also a useful **centered** Touchard bound. Put
$N\sim\operatorname{Bin}(m-1,1/B)$ and $\delta=\mathbb E[f_{N+1}-f_N]$.
Then

$$
\boxed{\displaystyle
\operatorname{Var}P\le
\min\left\{\frac{\nu-\mu^2}{B},
\frac{T_{2k}-T_k^2}{BL^2}-\frac{\lambda\delta^2}{B}\right\},
\qquad
\operatorname{Var}_{\mathrm P}P\le\frac{T_{2k}-T_k^2}{BL^2}.}
$$

One cannot obtain a centered variance bound just by squaring an upper
bound on the mean. The next argument proves it directly.

**Poissonized proof.** In a bin with $r$ balls, adding a ball increases $Y$
by at most $D(r)=(r+1)^k-r^k$. Indeed, each coordinate count increases
by at most one, and $\prod_c(x_c+1)-\prod_c x_c$ is nondecreasing in each
$x_c\in[0,r]$. Hence $Y$ and $R^k-Y$ are both increasing functions of the
counts of the possible marks. In the Poisson model those counts are independent.
Positive association of increasing functions of independent variables gives
$\operatorname{Cov}(Y,R^k-Y)\ge0$, so $\operatorname{Var}Y\le\operatorname{Var}(R^k)$.

**Fixed-size proof.** Reveal the $m$ independent marked balls in order and
write $Z=\sum_b Y_b$. Given the first $i$ balls, let $J_i$ be the conditional
expected difference between $Z$ and the same statistic with ball $i$ deleted.
The Doob martingale difference is $J_i-\mathbb E[J_i\mid\mathcal F_{i-1}]$
because the deleted statistic does not involve ball $i$. By symmetry
$\mathbb E J_i=L\delta$. Orthogonality and Jensen's inequality give

$$
\operatorname{Var} Z\le \sum_{i=1}^m \mathbb E J_i^2 - m(L\delta)^2.
$$

In the selected bin, let $A$ count previous balls and $Q,S$ count two independent
copies of the future balls. They are independent binomials with parameters
$i-1,m-i,m-i$, respectively, and common success probability $1/B$. The
increment bound yields

$$
\mathbb E J_i^2\le \mathbb E[D(A+Q)D(A+S)].
$$

For $x\in[(i-1)/m,i/m]$ replace these three variables by independent Poisson
variables $A_x,Q_x,S_x$ of means $\lambda x,\lambda(1-x),\lambda(1-x)$.
Each new mean is at least the corresponding binomial mean. The product
polynomial has nonnegative coefficients, so the moment comparison above
bounds the expectation from above after replacement.

Set $K(x)=\mathbb E[(A_x+Q_x)^k(A_x+S_x)^k]$. Differentiating a Poisson
expectation in its mean gives the expected forward difference. The difference
in the shared component minus the two private differences gives

$$
K'(x)=\lambda\,\mathbb E[D(A_x+Q_x)D(A_x+S_x)].
$$

Averaging on each interval and adding shows
$\sum_i\mathbb E J_i^2\le (m/\lambda)(K(1)-K(0))=B(T_{2k}-T_k^2)$.
Divide by $(BL)^2$ to finish.

### When the bounds are tight

For fixed $k,\lambda$, the Poisson mean and variance bounds are attained
to leading order as $t\to\infty$ after scaling by $L$ and $BL^2$.
For the fixed-size law let $m/B\to\lambda>0$ as $B\to\infty$ with fixed
$k,t$. Expanding the two-bin generating function about the product of the
one-bin functions gives

$$
B\operatorname{Var}P\longrightarrow
\nu_{\mathrm P}-\mu_{\mathrm P}^2-\lambda(\mu_{\mathrm P}'(\lambda))^2 .
$$

Indeed, with $u=z_1-1$, $v=z_2-1$, the leading difference is
$-(m/B^2)uv\exp((m/B)(u+v))$. Summing with the coefficients $c_i c_j$
produces the squared derivative. Subsequently letting $t\to\infty$ gives

$$
\lim_{t\to\infty}\lim_{B\to\infty} BL^2\operatorname{Var}P
=T_{2k}-T_k^2-\lambda(T_k'(\lambda))^2.
$$

Here $L\delta\to T_k'(\lambda)$ in the same successive limits, by the
Poisson forward-difference identity and the increment bound. Thus the
subtraction in the fixed-size upper bound captures the leading loss in
variance from fixing the total.


## 3. A conditional Bernstein bound for the maximum

### A cap on all occupancies

Write $s=r_0-1$, let $A_s=\{\max_b R_b\le s\}$ in one trial, and set
$p_s=\Pr(A_s)$. Use only the feasible caps
$\lceil m/B\rceil\le s\le m$. The candidate $s=m$ has no truncation.
Put

$$
H_s(z)=\sum_{r=0}^s z^r/r!,\qquad
N_s(b,n)=n![z^n]H_s(z)^b.
$$

$N_s(b,n)$ counts allocations of $n$ labeled balls to $b$ bins obeying the
cap. In particular $N_s(0,n)=\mathbf 1_{\{n=0\}}$. Counting the balls
assigned to a distinguished bin gives

$$
p_s=\frac{N_s(B,m)}{B^m},\qquad
\pi_s(r)=\Pr(R_1=r\mid A_s)
=\frac{\binom mr N_s(B-1,m-r)}{N_s(B,m)}
\quad (0\le r\le s).
$$

Thus the exact conditional mean, variance and upper endpoint for **one**
tuple count $Y_b$ are

$$
\eta_s=L\sum_r\pi_s(r)f_r,\qquad
v_s=L^2\sum_r\pi_s(r)w_r-\eta_s^2,\qquad
h_s^*=\min(s,t)^k .
$$

The missing-mass term can be evaluated exactly. A simpler union bound
is also available. For $R\sim\operatorname{Bin}(m,1/B)$,

$$
\Pr\{\max_{u,b}R_{u,b}\ge r_0\}
=1-p_s^U\le U(1-p_s)\le UB\,\Pr\{R\ge r_0\}.
$$

If $r_0>\lambda$, the binomial tail is at most
$\exp[-r_0\log(r_0/\lambda)+r_0-\lambda]$ by the Poisson MGF bound.
The exact solver retains $1-p_s$ for the single trial. The fast solver
uses an upper enclosure of this probability, as described in Section 6.

### Why negative association still holds

Conditioning can destroy negative association in general. Here the capped
law has masses proportional to $\prod_b 1/r_b!$ on $0\le r_b\le s$,
$\sum_b r_b=m$. This is the law of independent truncated Poisson variables
given their sum. The following argument proves the needed property, including
the original multinomial case $s=m$.

1. For independent integer variables with log-concave masses on intervals,
   conditioning their sum to increase by one allows a coupling in which
   no coordinate decreases. For two variables with masses $p,q$, the
   first marginal given sum $n$ is proportional to $p(r)q(n-r)$.
   The likelihood ratio for sum $n+1$ versus $n$ is proportional to
   $q(n+1-r)/q(n-r)$, increasing in $r$ on the common support. The
   support endpoints also shift to the right or stay fixed. Thus each
   marginal is stochastically increasing. By applying the second marginal's
   ordering to the first, the new first coordinate is also stochastically
   bounded above by the old first coordinate plus one. Coupling the first
   coordinates by a common uniform quantile makes their increment either
   zero or one, as required for both coordinates.
2. Convolution preserves log-concavity for such masses. One proof observes
   that the matrices $(p(j-i))_{i,j}$ have nonnegative minors of order two
   by the decreasing successive ratios. Matrix multiplication convolves
   the masses and the order-two Cauchy–Binet formula preserves the signs.
   Grouping all but one variable by their sum and applying the two-variable
   coupling inductively proves the claim in any dimension.
3. Given the total in a subset of bins, that subset and its complement
   are conditionally independent at fixed grand total. The conditional
   expectation of an increasing function on the subset increases with
   its subtotal, while that of an increasing function on the complement
   decreases. Their covariance is therefore nonpositive. This proves
   negative association for disjoint sets of bins because $1/r!$ on
   the capped interval is log-concave.
4. Prepare independent mark sequences for each bin and use the first
   $r$ entries for load $r$. Each $Y_b$ is nondecreasing in that load.
   Conditional expectations of increasing functions of disjoint groups
   of the $Y_b$ are increasing functions of the corresponding loads, and
   the groups are independent given the loads. Negative association
   therefore holds for the marked counts under $A_s$.

### Lattice threshold, support and Bernstein factor

The event in question is equivalent to some trial having $\sum_b Y_b\ge n$,
where

$$
n=\left\lceil BL(1+\varepsilon)\mu\right\rceil,\qquad x=n/B,\qquad
\Delta_s=x-\eta_s.
$$

The ceiling is taken **before** any numerical rounding. For a feasible cap
let $d_s=\min(s,t)$ and write $\min(m,Bd_s)=q d_s+\ell$ with
$0\le\ell<d_s$. The largest attainable total is

$$
K_s=q d_s^k+\ell^k .
$$

Indeed $\sum_b\min(R_b,d_s)\le\min(m,Bd_s)$, and convexity maximizes the
sum of the $k$th powers by filling the largest loads first. These loads can
realize distinct marks in every coordinate up to $d_s$. Any excess beyond
$Bt$ can be placed within the cap without reducing coverage.

Use the following branches in order.

$$
\beta_s=
\begin{cases}
0 & n>K_s,\\
1 & \Delta_s\le 0,\\
0 & v_s=0\text{ and }\Delta_s>0,\\
\exp\!\left(-\dfrac{B\Delta_s^2}
 {2[v_s+(h_s^*-\eta_s)\Delta_s/3]}\right)&\text{otherwise}.
\end{cases}
$$

Then $\Pr(\sum_b Y_b\ge n\mid A_s)\le\beta_s$. For the nontrivial case
put $Z_b=Y_b-\eta_s$ and $c=h_s^*-\eta_s$. Products of nonnegative
increasing functions have expectation at most the product of expectations
under negative association. For $0<\theta<3/c$ the one-sided Bernstein
MGF bound therefore gives

$$
\log \mathbb E\!\left[\exp\!\left(\theta\sum_b Z_b\right)\mid A_s\right]
\le \sum_b\log\mathbb E[e^{\theta Z_b}\mid A_s]
\le \frac{Bv_s\theta^2}{2(1-\theta c/3)} .
$$

The scalar inequality follows from
$e^{\theta z}\le 1+\theta z+\theta^2 z^2/[2(1-\theta c/3)]$
for $z\le c$. For $z<0$ the quadratic Taylor upper bound suffices.
Markov's inequality with $\theta=\Delta_s/(v_s+c\Delta_s/3)$ gives
the displayed factor.

### Optimal integer cutoff

Define $b_s=1-p_s+p_s\beta_s$. Splitting on the maximum occupancy over
all trials and using conditional independence across trials gives

$$
\begin{aligned}
\Pr\{M_U\ge (1+\varepsilon)\mu\}
&\le (1-p_s^U)+p_s^U[1-(1-\beta_s)^U]\\
&=1-(1-b_s)^U\\
&\le\min\{1,U b_s\}
\le\min\{1,U[B\Pr(R\ge s+1)+\beta_s]\}.
\end{aligned}
$$

The penultimate expression is the union bound targeted by the module.
The cutoff optimizing that bound, with ties resolved by the largest
minimizer of the unclipped one-trial expression, is

$$
\boxed{\displaystyle
r_0^*(B,k,t,m,U,\varepsilon)=
1+\max\underset{\lceil m/B\rceil\le s\le m,\ s\in\mathbb Z}
{\operatorname{argmin}}\ \big[1-p_s+p_s\beta_s\big].}
$$

This finite formula needs no continuous relaxation. Both transformations
$b\mapsto\min(1,Ub)$ and $b\mapsto1-(1-b)^U$ are nondecreasing, so the
chosen optimizer does not depend on $U$. Clipping can produce additional
ties. This is optimality for the displayed bound. The probability of the
original event itself is independent of the auxiliary cutoff.

### Reading the bound as the number of trials grows

Write $b_*=\min_s b_s$. Along any parameter sequence, $U b_*\to0$
implies that the probability of reaching the threshold tends to zero.
If $b_*\to0$ and $U b_*\to\tau<\infty$, the independence bound tends
to $1-e^{-\tau}$. An actual limit of this form for the maximum requires
the same scaling for the true one-trial exceedance probability. In particular,
a union bound that reaches one does not establish that an exceedance is likely.

## 4. Where the rapid growth occurs

### Small loads and the first crossover

For fixed $k$, $T_k$ is a polynomial of degree $k$ in $\lambda$. There
is no singular phase transition at $\lambda=1$ and no super-polynomial
growth in $\lambda$. Nevertheless, different powers can dominate at very
different load scales. At small load,

$$
T_k(\lambda)=\lambda+(2^{k-1}-1)\lambda^2+O_k(\lambda^3).
$$

For $k\ge2$ the linear and quadratic terms are equal at
$\lambda=(2^{k-1}-1)^{-1}$. For $k=1$ the polynomial is linear.
An exact measure of acceleration is the log slope. Give $J$ weights
proportional to $\left\{\begin{smallmatrix}k\\j\end{smallmatrix}\right\}\lambda^j$.
Differentiating this finite sum gives

$$
\frac{d\log T_k}{d\log\lambda}=\mathbb E J,\qquad
\frac{d^2\log T_k}{d(\log\lambda)^2}=\operatorname{Var}J\ge0 .
$$

The actual Poissonized coverage has the expansion

$$
\mu_{\mathrm P}=\frac1L\left[\lambda+
\left(\frac{(2-1/t)^k}{2}-1\right)\lambda^2+O_{k,t}(\lambda^3)\right].
$$

For the fixed-size model the quadratic term in brackets is multiplied
by $1-1/m$ with the same order of remainder as $\lambda\downarrow0$.
This follows by expanding $G$ in factorial moments. In particular a small
alphabet can remove the initial positive curvature altogether.

### Which occupancies carry the mean?

Under Poissonization the contribution from load $r\ge1$ is
$u_r=e^{-\lambda}\lambda^r h_r^k/r!$. Its successive ratio and the
corresponding equality load are

$$
\frac{u_{r+1}}{u_r}=\frac{\lambda}{r+1}
\left(\frac{h_{r+1}}{h_r}\right)^k,\qquad
\lambda_r=(r+1)\left(\frac{h_r}{h_{r+1}}\right)^k .
$$

The increments of $h_r$ are nonincreasing, so $\lambda_r$ increases
strictly. With $\lambda_0=0$, occupancy $r$ is a largest contributor on
$[\lambda_{r-1},\lambda_r]$, with ties at the shared endpoints.
In particular the first change in the dominant occupancy occurs at

$$
\boxed{\displaystyle\lambda_1=\frac{2}{(2-1/t)^k}.}
$$

It occurs by unit load exactly when $(2-1/t)^k\ge2$. For
$\lambda\ll\lambda_1$ all the ratios are at most $\lambda/\lambda_1$
and a geometric sum bounds the contribution beyond one ball. The
occupancy crossover is distinct from equating powers of the polynomial,
since the Poisson weights include $e^{-\lambda}$.

For fixed $m$ and $B>1$, the corresponding exact ratio, for $1\le r<m$, is

$$
\frac{m-r}{(B-1)(r+1)}\left(\frac{h_{r+1}}{h_r}\right)^k .
$$

The first crossover therefore requires $m\ge 2$ and
$(m-1)/(B-1)\ge\lambda_1$. With $B=1$ the only load is $m$.
For $t=1$ coverage is the fraction of nonempty bins for every $k$.

### Large order and when Touchard growth transfers to coverage

For the raw Poisson power moment replace $h_{r+1}/h_r$ by $(r+1)/r$.
The successive crossover loads become $(r+1)(r/(r+1))^k$.
For fixed $\lambda>0$ and $k\to\infty$, Stirling's formula applied to
$e^{-\lambda}\lambda^r r^k/r!$ gives the leading exponent
$k\log r-r\log(r/\lambda)+r-\lambda$. It is stationary at

$$
r_* \log(r_*/\lambda)=k,\qquad r_*=\frac{k}{W_0(k/\lambda)}
$$

where $W_0$ is the principal Lambert function. Hence

$$
\log T_k(\lambda)
=k\log r_*-k+r_*-\lambda+O_\lambda(\log k).
$$

For the lower bound take the integer nearest $r_*$. For the upper bound
sum up to $2k$ using the continuous maximum, then bound the remaining
terms by the decreasing successive ratio, which is $O_\lambda(1/k)$
there. This is super-polynomial growth **in $k$**. At unit load $T_k(1)$
is the $k$th Bell number.

The raw growth describes coverage only when the coupon and fixed-total
corrections are small. For example,

$$
0\le 1-\frac{L\mu}{T_k}
\le \frac{k(k-1)}{2m}
 +\frac{k}{2t}\left(\frac{T_{k+1}}{T_k}-1\right).
$$

The first term uses $1-(m)_j/m^j\le\binom j2/m$ by a union bound on
repeated labels. The second uses the coupon loss and
$F_{k+1}-F_k\le T_{k+1}-T_k$ since $r^k(r-1)$ has nonnegative
falling-factorial coefficients. In the Poissonized case drop the first term.
Thus the crossover can be sharp for large $k$ and a large alphabet, but
the raw polynomial alone cannot force rapid growth of $\mu$.
At fixed $t>1$ and fixed load law, $h_r^k\to0$ for every finite $r$,
so the coverage mean tends to zero by dominated convergence.


## 5. Numerical evaluation and checks

The Python module needs only the Python 3.11+ standard library. Pass the inputs directly
and keep $\varepsilon$ as a decimal string or a `Fraction` for an exact
threshold.

```python
from coverage_tail import evaluate_tail

result = evaluate_tail(B, k, t, m, U, eps, dps=60, method="auto")
mean = result["expectation"]
variance = result["variance"]
r0 = result["r0"]
union_bound = result["tail_bound"]
```

The command-line interface accepts the same six positional arguments and
the options `--dps` and `--method`. It prints JSON with decimal values as
strings. The default precision is 60 significant digits.

| Method | Behavior |
|---|---|
| `auto` | Uses the fast solver for $64<m\le B$ and exact counting otherwise |
| `fast` | Requires $m\le B$. Uses bounded inclusion-exclusion and bisection, including on small inputs |
| `exact` | Original finite counting search over all feasible caps, with certified pruning |

The automatic switch is a performance choice. Both solvers bound the original
fixed-size experiment. The fast solver can return a more conservative bound
and a different cutoff. Use exact mode to reproduce the original optimizer
on small instances. The accompanying PDF covers that original counting
method. Section 6 below documents the fast solver.

| Returned field | Meaning |
|---|---|
| `expectation`, `variance` | Exact fixed-size formulas evaluated to the requested precision |
| `poisson_expectation`, `poisson_variance` | Moments in the independent Poisson model |
| `touchard_upper`, `expectation_upper` | $T_k/L$ and $\min(1,F_k/L)$ |
| `touchard_variance_upper` | $(T_{2k}-T_k^2)/(BL^2)$ |
| `variance_upper` | Minimum of the negative-association and corrected Touchard bounds |
| `method` | Solver actually used |
| `threshold_count`, `threshold_count_upper` | Lower and upper integers enclosing $n$. The bound uses the lower endpoint |
| `r0` | First excluded occupancy $s+1$, or $m+1$ for no cap |
| `occupancy_tail` | Upper bound on $1-p_s$, exact before rounding in exact mode |
| `conditional_bound` | Conditional Bernstein factor or an upper bound on it |
| `single_trial_bound` | Upper bound on $b_s$ for the selected cap |
| `tail_bound`, `iid_tail_bound` | $\min(1,Ub_s)$ and the independence bound $1-(1-b_s)^U$ |

### Exact counting and optimization

The fixed-size moments and cutoff comparisons use integers and rational
numbers up to the exponential evaluation. The denominator of a full marked
allocation is $(Bt^k)^m$. For cap $s$ use $N_s(B,m)L^m$ instead.
The recurrence used in the code follows by differentiating $H_s(z)^b$.
With $N_s(b,0)=1$ it gives

$$
N_s(b,n)=\sum_{j=1}^{\min(s,n)}
  \left[b\binom{n-1}{j-1}-\binom{n-1}{j}\right]N_s(b,n-j).
$$

The algorithm considers all feasible integer caps, with the following
shortcuts.

* When the unrestricted event is impossible its bound is zero. Among
  lower caps for which $n>K_s$, only the largest can improve the optimum
  because $1-p_s$ decreases.
* For $t=1$, $Y_b$ is Bernoulli. For $B>1$ the ratio of the capped load
  mass to the uncapped mass is proportional, up through $s$, to the
  probability that $m-r$ balls obey the same cap in $B-1$ bins. This ratio
  increases weakly in $r$ and vanishes above $s$. Its value at zero
  cannot exceed one, since otherwise the capped law would have a strictly
  smaller mean load, contradicting symmetry. Thus $\eta_s\ge\eta_m$.
  For $\eta_s<x\le1$ the Bernstein exponent is proportional to
  $(x-\eta_s)^2/[(1-\eta_s)(x+2\eta_s)]$, decreasing in $\eta_s$.
  The support maximum is the same for every feasible cap. Consequently
  the unrestricted cap wins, including ties.
* Once the support reaches the target and the conditional variance is
  positive, those properties persist for larger caps. Let $e=1-p_s$,
  $H=\min(t,m)^k$. For any $s'>s$,
  $\eta_{s'}\ge\max(0,\eta_m-eH)$ and
  $v_{s'}\ge\max(0,v_m-eH^2)$. The latter follows by bounding
  $\mathbb E[(Y_b-\eta_{s'})^2]$ above by $v_{s'}+eH^2$ and below by
  $v_m$. For $h\ge x$, the Bernstein factor increases with the mean,
  variance and endpoint $h$. To see the mean dependence, write its
  exponent magnitude as $3B\Delta^2/[6v+2(h-x+\Delta)\Delta]$,
  increasing in $\Delta>0$. Substituting the two lower bounds and
  $h_{s+1}^*$ gives a lower bound on every remaining score. Stop only
  when it exceeds the best known score.

A cap costs $O(ms)$ integer operations for the recurrence. In the worst
case scanning all caps uses $O(m^3)$ integer operations and $O(m+k^2)$
stored numbers. The integers themselves can have order $m\log(Bt^k)$
bits. This exact method is intended for small to moderate $m$.

### Rounding and verification

`Decimal` evaluates the Poisson generating functions with guard digits and
cancels the constant terms algebraically in the variance. The fixed-size
tail calculation is independent of these numerical Poisson moments.
For probability bounds, division is directed and the correctly rounded
`Decimal.exp` is enclosed using adjacent representable decimals.
Competing cutoff intervals are refined at higher precision if needed.
Upper bounds are rounded upward. Repeated doubling with
$x+y(1-x)$ evaluates the independence bound without subtracting a number
very close to one from one.

Run the tests from the directory containing the module.

```sh
python -m unittest -v test_coverage_tail
```

The suite enumerates all marked assignments for small systems, evaluates
both the true maximum probability and every conditional cutoff, and
independently computes Poisson moments from a distinct-coupon Markov chain.
It also checks the search against unpruned scans, exact threshold equality,
impossible events, small or saturated means, and input validation.


## 6. Fast evaluation for $m\le B$

The fast solver evaluates the same finite-$m$ generating functions and
uses the conditional Bernstein inequality of Section 3. The main change is
how it certifies a score for a candidate cap. It computes upper bounds
on the excluded probability, conditional mean and conditional variance.
Write them as $q,\eta^+,v^+$. With the same support and threshold checks
as in Section 3, the resulting conditional factor $\beta^+$ gives the score

$$
q+(1-q)\beta^+ \ \ge\ 1-p_s+p_s\beta_s.
$$

The right-hand side is increasing in the excluded probability and in
$\beta_s$. For a feasible threshold the Bernstein factor is increasing in
both moments used here, as shown in Section 5. Taking the smallest *evaluated*
upper bound preserves the probability guarantee even when a cutoff is skipped.

### Fixed-size moments and the integer threshold

Instead of forming $(Bt^k)^m$, represent a probability by integer endpoints
in units of $1/D$, where $D$ is a power of ten set by the requested precision
with guard digits for $B,m,k,t$. Raise the nonnegative generating-function
bases to the power $m$ by binary squaring, rounding the lower product down
and the upper product up at every step. A negative coefficient swaps the
endpoints of its term. This costs $O(k^2 \log(m+1))$ bounded-precision
products for the generating functions.

Use the midpoint for reporting the mean and variance. For the probability
bounds, use the upper mean and upper second moment, the lower mean when
subtracting its square, and a nonnegative lower bound on $\delta$ when
subtracting $\lambda\delta^2/B$. Thus the reported moment estimates never
serve as uncertified inputs to the tail bound.

Take the ceiling of both endpoints of $BL(1+\varepsilon)\mu$. If they
differ, resolve the threshold with integers when the denominator takes at
most 200,000 bits by the working size estimate. Otherwise refine the
precision. If the integer is still ambiguous, both endpoints are returned
and the smaller is used. This can only enlarge the event. Increasing
`dps` tightens the numerical enclosures.

### Small caps by bounded inclusion-exclusion

Fix $h=s+1$ and tag one bin. Let $g_r$ stand for $1$, $L f_r$ or $L^2w_r$,
respectively. The three quantities to enclose are the expectations of
$\mathbf 1_{A_s}$, $Y_1\mathbf 1_{A_s}$ and $Y_1^2\mathbf 1_{A_s}$.
Require the tagged load $r<h$ and apply inclusion-exclusion to the other
$B-1$ overflow events. Since the weights are nonnegative, odd partial sums
bound each quantity below and even partial sums bound it above.

For $j$ specified overflowing bins let $C_{j,a}$ count allocations of
$n=jh+a$ labeled balls among them with every load at least $h$. Start with
$C_{0,0}=1$ and zero elsewhere for $j=0$ or $a<0$. Removing the last ball
either leaves all $j$ bins above the lower limit or takes its bin from $h$
to $h-1$. Therefore

$$
C_{j,a}=j\left(C_{j,a-1}+\binom{jh+a-1}{h-1}C_{j-1,a}\right).
$$

For $j=0$ take only $a=0$. Put $b=B-j-1$. The unsigned term of order $j$ is

$$
\sum_{a=0}^{m-jh}
\underbrace{\binom{B-1}{j}\binom mn C_{j,a} B^{-n}}_{W_{j,a}}
\sum_{r=0}^{\min(s,m-n)}
\binom{m-n}{r}B^{-r}(b/B)^{m-n-r}g_r .
$$

For fixed $n$, the weights multiplying $g_r$ have consecutive ratio
$(m-n-r)/[(r+1)b]$. If $b=0$ a feasible term here has $n=m$, so no ratio
is needed. The solver starts the weights with binary squaring, then propagates
integer endpoints. The inner sum is at most $1,H,H^2$, respectively, with
$H=\min(s,t)^k$.

The excess index $a$ can also be truncated **with a certified remainder**.
An assignment counted by $C_{j,a+1}$ has at least $a+1$ removable balls.
Counting pairs consisting of an assignment and a removable label gives
$(a+1)C_{j,a+1}\le(n+1)j C_{j,a}$. Consequently

$$
\frac{W_{j,a+1}}{W_{j,a}}\le\frac{j(m-n)}{B(a+1)}
\le\frac{j}{a+1}.
$$

For the first omitted index $a\ge j$, multiply $W_{j,a}/(1-j/(a+1))$
by the applicable bound $1,H,H^2$ and add it to the upper endpoint of the
unsigned term. No probability is silently discarded. The order limit is
$J=\max(12,\lfloor\mathrm{dps}/3\rfloor)$ and the excess limit is
$A=\max(32,\mathrm{dps})$. These are work limits. Correctness follows from
the alternating bounds and the geometric remainder at every such limit.

Divide the joint moment intervals by the probability interval to get
conditional moments. A positive lower bound $p$ on $p_s$ also gives
$\eta_s\le\eta_m/p$ and $v_s\le v_m/p$, using
$v_s\le\mathbb E[(Y_1-\eta_m)^2\mid A_s]$. If no positive lower
probability is available, the trivial range bounds remain valid.

Two inexpensive checks avoid many of these sums.

* Negative association of the decreasing events $R_b<h$ gives
  $p_s\le(1-\Pr(R=h))^B$. Skip the candidate if its excluded probability
  alone is already too large.
* Given $R_1=r\le s'$, the probability that the other bins obey cap $s'$
  increases weakly with $r$ since they receive fewer balls. Thus the capped
  marginal stochastically dominates $R_1$ conditioned only on $R_1\le s'$.
  For all $s'\ge s$, the unconditional partial first and second moments
  through $s$ lower-bound both conditional raw moments. If the mean is at
  least $x=n_{\rm target}/B$, the factor equals one. Otherwise the partial
  second moment minus $x^2$, clipped below at zero, lower-bounds the
  conditional variance. Once the target is attainable, these lower bounds
  and the current range endpoint give a lower bound on every later factor.
  Stop if that lower bound cannot beat the incumbent.

### Large caps by bisection

For $h=s+1\ge5$ use the smooth upper bound

$$
1-p_s\le B\Pr(R\ge h)\le
Q(s)=\frac{B e^{-\lambda}}{\sqrt{4h}}
\left(\frac{e\lambda}{h}\right)^h .
$$

Indeed, the binomial mass at $h$ is at most
$e^{-\lambda}\lambda^h/h!$. The extra factor is bounded by
$\exp(h/B-h(h-1)/(2m))\le1$. The successive mass ratios after $h$
are at most $1/(h+1)$ when $m\le B$. Sum the geometric series and use
$h!\ge\sqrt{2\pi h}(h/e)^h$ and $1+1/h\le\sqrt{2\pi/4}$.

Let $s_0$ be the first cap at least $3k+4$ with
$Q(s_0)\le10^{-\mathrm{dps}-5}$, or $m$ if none occurs earlier.
All larger caps have a common positive lower probability bound
$p=1-Q(s_0)$. Use the same upper moments $\bar\eta=\eta_m/p$ and
$\bar v=v_m/p$ throughout this range, rounded outward. For $s\ge t$ this
upper envelope is dominated by the unrestricted candidate $s=m$.
A binary search using $K_s$ locates the first attainable threshold.

On the attainable unsaturated range with $\Delta=x-\bar\eta>0$ the
solver locates the minimum of the smooth **additive** envelope
$Q(s)+e^{-z(s)}$ with

$$
z(s)=\frac{3B\Delta}{2(s^k+d)},\qquad
d=3\bar v/\Delta-\bar\eta.
$$

There is at most one change in the sign of its derivative. To see this, put
$L_h=\log(h/\lambda)+1/(2h)$. The decreasing term has derivative magnitude
$Q L_h$ with log derivative $-L_h+L_h'/L_h<-1$ on this range. The positive
derivative of the other term is $e^{-z}z k s^{k-1}/(s^k+d)$.
Because $\eta_m\le T_k(1)\le k^k$ and $s\ge3k+4$, we have
$s^k+d\ge s^k/2$. The log derivative of the positive derivative is
therefore at least $-(3k+1)/s>-1$. Their ratio is monotone, permitting
bisection in logarithms even for extremely small probabilities.

The code checks nearby integers and endpoints, scoring each with the
sharper mixture $Q+(1-Q)\beta^+$ and outward rounding. Bisection selects
candidates only. A rounding ambiguity in that search cannot invalidate
a returned bound. The fast cutoff need not minimize the original exact
conditional score over all integers.

### Cost and checks

For fixed $k$ and precision, $s_0=O(k+\mathrm{dps}+\log B)$ and the
remaining searches take $O(\log(m+1))$ steps. The prefix uses at most
$O(J A s_0^2)$ tagged-load updates and $O(J s_0)$ bounded-precision
powers, each with $O(\log(m+1))$ multiplications. Computing binomial
coefficients and operating on integers still incur bit costs. There is
no table indexed by all $m$ balls or $B$ bins in the fast method.
The precision controls numerical rounding and work limits. It does not
promise that a conservative bound agrees with the exact search to that
many digits.

The tests force fast and exact modes on 900 small parameter combinations,
check intentionally truncated sums against the original exact counts,
and compare the bisection candidates with scans of the smooth envelope.
Large smoke tests disable both original counting routines to catch any
accidental fallback. Boundary tests cover ambiguous integer thresholds
and probabilities below the normal exponent range. When an exponential
underflows, its upper enclosure uses a positive adjacent decimal.


## 7. A certificate for the fast method's excess over the exact optimum

Let $q_s=1-p_s$ and $b_s=q_s+(1-q_s)\beta_s$ be the **ideal** conditional
Bernstein score in Section 3, including the support and threshold rules.
Write $b_*=\min_s b_s$ and $G(u)=\min(1,Uu)$. The comparator is
$G(b_*)$, the optimized union bound in real arithmetic. Let $F$ be the
returned `tail_bound`, including upward rounding. We seek to bound
$F-G(b_*)$. Neither endpoint estimates the difference from the true
probability.

Find numbers $l\le b_*\le w$ as follows. The reported certificate is

$$
\boxed{0\le\max(0,F-G(w))\le F-G(b_*)\le F-G(l).}
$$

Both comparisons remain valid after clipping. When $G(l)>0$, the
relative excess lies between $F/G(w)-1$ and $F/G(l)-1$. If $G(l)=0$
use the absolute gap. For independent trials the same upper-gap rule
uses $1-(1-u)^U$ in place of $G$, applied to the corresponding returned
bound. All lower endpoints are rounded down and upper endpoints up.
The solver keeps the original fast score so its conservatism can be measured.

### Lower bounds for the prefix

For each small cap the calculation in Section 6 already brackets all three
joint quantities $p_s$, $a_s=\mathbb E[Y_1\mathbf1_{A_s}]$ and
$c_s=\mathbb E[Y_1^2\mathbf1_{A_s}]$. Superscripts $-$ and $+$ denote
lower and upper endpoints. Use

$$
q_s^- = 1-p_s^+,\qquad
\eta_s^- = a_s^-/p_s^+,\qquad
v_s^- = \max(0,c_s^-/p_s^+-(\eta_s^+)^2).
$$

If the lower probability is zero, the trivial moment lower bounds zero
suffice. Substitute the lower moments into the Bernstein factor to obtain
$\beta_s^-$. Use the **upper** endpoint of the threshold count, since a
larger threshold decreases the score. This includes the case in which
the larger threshold exceeds the support. For an attainable threshold,
the zero-variance case has mean at least the threshold, since the sum
would be constant. Hence the monotone continuous formula is safe when a
lower variance bound happens to be zero and the lower mean is below target.

Now $q_s^-+(1-q_s^-)\beta_s^-\le b_s$ by monotonicity in both inputs.
The code also retains the negative-association lower bound on overflow.
A cap rejected on overflow alone contributes that lower bound. If two
successive caps cannot attain the threshold, the earlier score is at
least the next score because both equal their overflow probabilities.
If a lower bound on all later factors already exceeds the incumbent,
that incumbent is a valid lower bound for that remaining block.
The unrestricted candidate always contributes its own lower score.
For $t=1$ the optimality argument in Section 5 applies, and for $m=1$
there is only one feasible cap.

### Covering the entire suffix in logarithmic time

Use the suffix boundary $s_0$ of Section 6. Write $e=Q(s_0)$ rounded up,
$H=\min(t,m)^k$, and let $a,c$ be the partial unconditional first and
second moments through $s_0-1$. Common lower moments for every $s\ge s_0$
are

$$
\eta_-=\max(a,\eta_m^- - eH),\qquad
v_-=\max(0,c-\bar\eta^2,v_m^- - eH^2).
$$

Here $\bar\eta=\eta_m^+/(1-e)$. The partial-moment bounds follow from
the increasing tilt in Section 6. For the other variance bound,
$v_m\le\mathbb E[(Y_1-\eta_s)^2]\le v_s+eH^2$.
Using these common lower moments gives a function $D(s)\le\beta_s$
that is nondecreasing in $s$. Indeed, it is zero below the support
threshold and subsequently increases with the endpoint $\min(s,t)^k$.

To get a lower bound on overflow without summing a long binomial tail,
put $h=s+1\le m$, $\rho=(m-h)/[(B-1)(h+1)]$ and
$P_h=\Pr(\operatorname{Bin}(m,1/B)=h)$. Define
$C=h(1+\log(\lambda/h))-\tfrac12\log(2\pi h)$. Then

$$
\begin{aligned}
\log P_h &\ge C-\frac1{12h}
-\frac{h(h-1)}{2(m-h+1)}-\frac{m-h}{B-1} =: L_h,\\
\log P_h &\le C-\frac1{12h+1}
-\frac{h(h-1)}{2m}-\frac{m-h}{B} =: V_h .
\end{aligned}
$$

These follow by writing
$P_h=\lambda^h(1-1/B)^{m-h}\prod_{i=0}^{h-1}(1-i/m)/h!$,
using $-z/(1-z)\le\log(1-z)\le-z$, and applying Robbins' factorial
inequalities with log remainders $1/(12h+1)$ and $1/(12h)$.
The implementation brackets $2\pi$ between $6.283185$ and $6.283186$.
The first two masses lower-bound the binomial tail. Negative association
bounds the probability that no bin overflows. With
$y=B(1+\rho)\exp(L_h)$ this gives

$$
A(s)=\frac{y}{1+y}\le 1-\exp(-y)\le q_s.
$$

Use $A(m)=0$. To cover an integer interval $[i,j]$, monotonicity of the
**actual** overflow gives $q_s\ge q_j\ge A(j)$, while
$\beta_s\ge D(i)$ throughout the interval. In particular any split is
valid. The implementation bisects to find where $A$ and $D$ cross,
scores at most five neighboring integers with
$A(s)+(1-A(s))D(s)$, bounds the entire left block by $A$ at its right
endpoint, and bounds the right block by $D$ at its left endpoint.
An imperfect split affects tightness only. Take the minimum over the
prefix and all these block bounds to get $l$. This adds $O(\log(m+1))$
scalar evaluations and constant extra storage to the fast search.

### An upper witness and a positive lower gap

At the chosen cap, consecutive binomial mass ratios are bounded by
$\rho<1$ because $m\le B$. Hence
$q_s\le B\exp(V_h)/(1-\rho)$. Intersect this with the fast upper
bound on $q_s$, giving $\tilde q$. Then
$w=\tilde q+(1-\tilde q)\beta_s^+$ is an upper bound on $b_*$
even if this cap is suboptimal. Use zero overflow for $s=m$.
This extra check is useful when the smooth estimate overstates overflow.

| Field | Quantity |
|---|---|
| `tail_optimum_lower`, `tail_optimum_upper` | Outward enclosure of $G(b_*)$ |
| `tail_gap_lower`, `tail_gap_upper` | Outward enclosure of $F-G(b_*)$ |
| `single_trial_optimum_lower`, `single_trial_gap_upper` | One-trial optimum floor and upper gap |
| `iid_tail_optimum_lower`, `iid_tail_gap_upper` | Analogous guarantees for the independence bound |

### Numerical checks and interpretation

The 900 forced comparisons in `test_forced_fast_against_exact` give a
maximum certified union gap of $10^{-60}$ at 60 digits. This is specific
to that grid. The suite also checks the enclosures against unpruned
small-instance scans and tests both sides of the overflow inequalities
against integer counts.

For $B=10^{12}, k=4,t=1000,m=10^{11},\varepsilon=0.2$ the returned
cutoff is $r_0=99$. At 60 digits the following bounds hold, rounded
outward for display.

| $U$ | Fast union bound (approximate) | Certified absolute gap |
|---|---|---|
| $2$ | $2.43234\cdot10^{-243}$ | $[4.91301,4.91306]\cdot10^{-244}$ |
| $823\cdot10^{240}$ | $1$ | $[0.201264,0.201266]$ |
| $10^{245}$ | $1$ | $0$ |

In the first row the relative excess over the exact optimized union bound
is between 25.3113% and 25.3116%. The last row illustrates why the clipped
gap is more informative than multiplying a one-trial gap by $U$.
These are instance-specific guarantees, not a uniform percentage limit.

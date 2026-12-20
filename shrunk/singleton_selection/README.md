# Sharp small-query constants for singleton selection

## Result

There are $p$ independent uniform random tables with $N$ positions and the same set $\mathcal A$ of $N$ distinct binary output labels. One random position and its value $z_i$ are given in each table. A query XORs one value into a response register, coherently across addresses. The algorithm can abstain or name a table. It scores $+1$ if its given value occurs only once, $-1$ otherwise, and zero for abstention. Write $V_p$ for the optimal expected score under a hard cap of $q$ queries.

Suppose $q\to\infty$ and $q/\sqrt N\to0$. Put $H=(4-e)/(e-2)$. For each target $z$ let $t$ range over binary masks, and define

$$
 r_g=\Pr_{t\sim\pi}[t\cdot(g\oplus z)=1],\qquad
 L_z=\min_\pi\frac1{N-1}\sum_{g\ne z}\frac1{r_g},\qquad c_z=\frac2{\sqrt{L_z}} .
$$

The dot product is modulo two, and $1/0=+\infty$. Write $\overline{c^4}$ for the uniform target average and $c_*=\max_z c_z$. The sharp formulas are

$$
\boxed{\displaystyle
\frac{N^2 V_1}{q^4}=\frac{H}{\pi^2}\overline{c^4}+o(1),\qquad
\frac{N^2 V_p}{q^4}=\frac H4 c_*^4+o(1)\quad(p/N\to\infty).
}
$$

Here $\pi$ in $\pi^2$ is the circle constant. Since $1\le L_z\le2$ by uniform masks, the ratio is at least $\pi^2/4-o(1)$. Both leading terms are bounded. Their dependence on the alphabet is real.

* For a full binary register $N=2^b$, labels $0,\ldots,N-1$, each nonzero mask separates $N/2$ labels from the target. Averaging over those masks gives equal $r_g$, which minimizes the reciprocal average by convexity. Thus $c_z^2=2N/(N-1)$ and the limiting constants are **0.72319915** and **1.78442238**.
* For literal labels $1,\ldots,2^b$, the top bit separates the target $2^b$ perfectly, so $c_*=2$. For every other target the lower $b$ bits give at most $2^{b-1}$ separations among the first $2^b-1$ labels. Including the exceptional label adds at most one. Convexity gives $c_z^2=2+O(1/N)$ for these targets. The constants are **0.72319915** and **7.13768953**.
* For literal $N=2^b-1$ every mask separates at most $2^{b-1}$ labels. Hence both constants revert to the full-register limits. In particular there is no single limiting large-$p$ coefficient across all literal $N$.
* Even the one-instance coefficient can vary along subsequences. For $N=3\cdot2^b$ the zero-based labels have three equal groups identified by their top two bits. For each target, a mask on those bits alone can separate its group from both others, since the two nonzero differences are independent. Mix that mask with probability $1/6$ and uniform masks otherwise. The limiting reciprocal average is $(1/3)(12/5)+(2/3)(12/7)=68/35<2$. Literal labels exchange one label, which affects the average by $O(1/N)$ for the retained targets. Thus on this subsequence the one-instance coefficient stays strictly above the full-register limit.

The argument below derives the formulas directly. Constants in upper-bound errors can be chosen independently of the number of blocks and the alphabet. In particular the two formulas apply without choosing a subsequence, even when their right sides oscillate.

## 1. Rotating the table distribution

Condition on all given pairs. Let $n=N-1$, $u=n/N$, $\alpha=\arcsin(1/\sqrt N)$, $s=u^n\to e^{-1}$ and $d=1-2s$. Each of the $n$ remaining cells in a block is independently uniform. Purify one cell as a register with amplitudes $\cos x$ on the uniform miss vector $v$ and $\sin x$ on the target basis vector $z$. We will use $x=\alpha$ for a random cell and $x=0$ to condition on misses. The table controls the oracle in its computational basis. Measuring it at the end reproduces the classical distribution because the table is never overwritten. Record any adaptive measurements coherently, padding unused queries on known entries.

In the response basis with coordinates $2^{-b/2}(-1)^{t\cdot y}$ indexed by words $y$ of length $b$, XOR by $g$ has eigenvalue $(-1)^{t\cdot g}$ by changing variables in the sum. Distinct masks are orthogonal by pairing terms. Cancel the known target sign. The oracle in each address and mask sector now acts on the addressed cell by a diagonal $D_t$ with $+1$ at $z$ and $-1$ precisely on separated labels.

Take an optimal mask law for this block. A minimizer exists by compactness and has all $r_g>0$. For $b_t(g)=\mathbf1\{t\cdot(g\oplus z)=1\}$, differentiation toward a point mass at $t$ gives
$$
 \mathbb E_g[b_t(g)/r_g^2]\le L_z ,
$$
where the expectation is uniform on misses. Set $h_g=1/(\sqrt n L_z r_g)$ on misses, zero at $z$. Then $\langle v,h\rangle=1$ and $\|h\|^2\le2/L_z$ by averaging the inequality over uniform masks.

For a miss-space vector $w$ write $G_w=|z\rangle\langle w|-|w\rangle\langle z|$. Use
$$
 R(x)=\exp(xG_v)\exp(xG_{h-v}).
$$
The second factor fixes $v$, so $R(x)v$ gives exactly the desired prior. Work in the moving basis by replacing each oracle sector with $R(x)^{-1}D_t R(x)$. The initial table is now all $v$. This is just conjugation of the full algorithm, since nonquery operations act only on workspace. At zero the sector derivative is $[D_t,G_h]$, of norm
$$
 2\sqrt{\sum_g b_t(g)|h_g|^2}\le c_z .
$$
Every higher fixed derivative is bounded uniformly because both generators have bounded norm. A first derivative exchanges the target and miss subspaces. A second derivative preserves them.

Write $F(\mathbf x)$ for the resulting unit vector with angle $x_i$ in block $i$. Let $M_i$ be orthogonal final workspace projections for naming $i$, allowing unused space for abstention. This representation follows by storing the output in an extra register. Write $F^*=F(\alpha\mathbf1)$ and $F^{i0}$ for the same vector with angle $i$ set to zero. The score is exactly
$$
 \sum_i \left(2s\|M_i F^{i0}\|^2-\|M_i F^*\|^2\right).
$$

## 2. The second-order bound, uniformly in the number of tables

Use derivatives at zero. Let $E$ project onto no target anywhere in the moving basis, and $E_i$ onto no target within block $i$. Put $\epsilon=q\alpha$, and stack vectors indexed by $i$ in squared-sum norm. Define
$$
 A_i=M_i E F^{i0},\qquad B_i=\tfrac12\alpha^2 M_i E\partial_i^2F,\qquad
 Y_i=\alpha M_i\partial_i F.
$$

We detail the uniform Taylor estimates because a separate remainder bound per output would lose control for huge $p$. For complex $|x_i|\le1/q$ each query has norm at most $1+C/q$ by its direct sum form. The whole vector has norm at most $\exp C$. Integrating its power series on the unit circle along $F(t\mathbf x/q)$ extracts the homogeneous degree $k$ coefficient with norm at most $\exp C$ for $\|\mathbf x\|_\infty\le1$. The corresponding symmetric multilinear form has norm at most $e^C k^k/k!$ on unit inputs. Indeed extract the coefficient of the product of $k$ independent unit phases after inserting the sum of the phase-weighted inputs divided by $k$. This bound grows at most exponentially since $k^k/k!\le e^k$.

For evaluation at $\mathbf1-e_i$ expand each multilinear argument. In any term with $r$ copies of $e_i$, replace these by $r$ independent random sign vectors, multiply output $i$ by the product of their $i$th signs and average. This extracts the required term. Orthogonality of the $M_i$ bounds the stacked norm before averaging by the multilinear norm. The $2^k$ terms still cost only an exponential in $k$. Consequently all stacked tails of degree at least three are $O(\epsilon^3)$, including after output-dependent contractions.

By parity, $E(F^*-F^{i0})$ through degree two consists only of the two derivatives in block $i$. Mixed derivatives across different blocks leave a target in each. On the sector with a target outside $i$ and none inside, the two vectors agree through degree two. On the sector with exactly one target globally, inside $i$, the actual vector contributes just $Y_i$ through degree two, while the conditioned vector has no such component. Thus the score is bounded above by
$$
 2s\|A\|^2-\|A+B+O(\epsilon^3)\|^2
 -\|Y+O(\epsilon^3)\|^2+O(\epsilon^6).
$$
For the common outside sector we used $2s\|X\|^2-\|X+Z\|^2\le(1/d-1)\|Z\|^2$ by completing the square. Other sectors contribute only negatively.

For any two distinct query times, the stacked diagonal pair of derivative insertions has norm at most $c_*^2$. Use two independent sign vectors as above. Each signed insertion has norm at most $c_*$ by orthogonality of the query addresses. A single second derivative costs $O(1)$. Hence
$$
 \|B\|\le\tfrac12 c_*^2\epsilon^2+O(q\alpha^2).
$$
For nonnegative score the preceding quadratic bound now implies $\|A\|+\|Y\|=O(\epsilon^2)$, since $d$ is bounded below as $N$ grows.

### Why the single-target sector costs at least another squared slope

Within block $i$ alone vary the angle $x$ with all other angles zero. Write $U_i(x)$ for the tensor product of the $n$ rotations there. Returning to the original basis and retaining only misses gives the exact identity
$$
 E_i U_i(x) F(xe_i)=\cos^n(x) F(0).
$$
Every table with no target in that block picks up the same initial amplitude factor. Differentiate twice at zero. With $J_i=U_i'(0)$ this gives
$$
 E\partial_i^2F=-2E J_i\partial_iF-E(U_i''(0)+nI)F(0).
$$
The last operator on the all-miss sector is a sum of local copies of $I+E_{\rm cell}R''(0)E_{\rm cell}$, each annihilating $v$. Cross-cell derivatives are killed by $E$. At most $q$ cells can be orthogonal to $v$ in any tensor component of $F(0)$, since a query touches one cell. The sum has norm $O(\sqrt{nq})$ on this subspace by Cauchy–Schwarz over cells and the bound $q$ on the sum of their nonprior projectors. This estimate also holds after stacking with $M_i$ by applying it to $M_i F(0)$.

On the one-target input $\partial_i F$, $EJ_i$ replaces the target by $-h$ and sums over its location. Replacing by $-v$ costs at most $\sqrt n$ by Cauchy–Schwarz. The $v-h$ part costs $O(\sqrt q)$, since each resulting tensor sector with at most $q$ nonprior cells can receive that many locations. Explicitly project onto the orthogonal sectors indexed by the set of nonprior cells, apply Cauchy–Schwarz to the possible locations in each set, and sum. The input sectors indexed by target location and remaining set are orthogonal.

It follows that $\|B\|\le\alpha(\sqrt n+O(\sqrt q))\|Y\|+O(\alpha^2\sqrt{nq})$. The last error as written would be too large for slowly growing $q$. Here one must retain the small accepted amplitude. The same proof bounds it by
$$
 O(\alpha^2\sqrt{nq})\left(\sum_i\|M_i F(0)\|^2\right)^{1/2}.
$$
The factor is $O(\epsilon^2)$ because $A$ is that stacked vector plus terms of order $\epsilon^2$ by parity. Therefore $\|Y\|\ge\|B\|-o(\epsilon^2)$. Substitution and completion of the square yield
$$
 \Delta\le (1/d-2)\|B\|^2+o(\epsilon^4).
$$
The coefficient tends to $H$. This proves the many-block upper bound.

## 3. The sharper one-block restriction

For one block take a scalar component of $M_1 EF(x/(q c_z))$ along its second derivative, choosing its phase to make that derivative real. The resulting entire functions are even by target parity. Their values at zero tend to zero. On every fixed complex disk their moduli are bounded by $\exp(|\operatorname{Im}x|+O_{\rm disk}(1/q))$. Indeed expand each query around the real part of its argument, where it is unitary and its derivative has norm at most $c_z+O_{\rm disk}(1/q)$. Multiply the $q$ bounds. Free gates are isometries.

Along a subsequence attaining the largest limiting curvature we can pass to a limiting entire function $f$ with the same properties. To see this, extract convergent subsequences of each Taylor coefficient successively and take a diagonal subsequence. Circle coefficient bounds on twice each disk give uniform convergence of the tails and of each fixed derivative on the smaller disk.

Here is the needed curvature inequality, including its proof. For $a=\pi/2$ put $g(w)=f(\sqrt{w^2-a^2})$, which is entire and even by the power series. Then $g(a)=0$, $g'(a)=a f''(0)$ and $|g(j\pi)|\le1$ for integers $j\ge1$. Integrate
$$
 \frac{w^2 g(w)}{(w^2-a^2)^2\sin w}
$$
around squares with real and imaginary sides at $\pm(k+1/2)\pi$. The integral vanishes in the limit, since the square root is $\pm(w+O(1/w))$ and $|\sin w|$ is bounded below there by a fixed multiple of $e^{|\operatorname{Im}w|}$. Subtracting each simple pole's principal part leaves a holomorphic function on the square with zero integral, while each removed term integrates to $2\pi i$ times its coefficient. The origin is removable, and the poles at $\pm a$ have combined coefficient $g'(a)/2$. Thus
$$
 g'(a)/2=-2\sum_{j\ge1}(-1)^j g(j\pi)\frac{(j\pi)^2}{((j\pi)^2-a^2)^2}.
$$
All weights after the alternating sign are positive. The same identity for $g(w)=\cos w$ evaluates the absolute bound as $1/2$. Hence $|f''(0)|\le2/\pi$, with equality for $f(x)=\cos\sqrt{x^2+a^2}$. This gives $\|B\|\le(c_z^2/\pi+o(1))\epsilon^2$. The subsequence argument allows varying alphabets and targets. Average over the known target to obtain the stated upper bound.

## 4. A one-query walk for the actual XOR oracle

We construct the matching lower bounds. For uniform error estimates first mix a fixed fraction $\delta>0$ of uniform masks into the minimizing distribution. Now $r_g\ge\delta/2$ on misses and $L=\mathbb E_g 1/r_g\le L_z/(1-\delta)$. All constants below may depend on $\delta$. Take $\delta$ to zero after the asymptotic limit.

Let $v$ now denote the response vector of square roots of mask probabilities. Let $P_g$ be the diagonal projector onto masks separating $g$ and $z$, so $\|P_g v\|^2=r_g$. The reflection $S=2P_g-I$ at each position costs one XOR query in the mask basis with the known signs corrected. Allow a dummy position of known target value and weight $b$, giving each real unknown position weight $(1-b)/n$. A dummy query can use the known position. Write $U$ for the square-root weight vector. Let $\Pi$ project onto the span of $U\otimes v$ together with the full space having response orthogonal to $v$. One step is $(2\Pi-I)S$.

For a table let $K$ count hits, $x=K/n$ and
$$
 D(t)=\frac1n\sum_{\text{miss }j}(r_{g_j}-t)^{-1},\qquad
 \bar D(t)=\mathbb E_g(r_g-t)^{-1}.
$$
For $x+b$ sufficiently small the equation
$$
 \mu D(\mu)=b/(1-b)+x
$$
has a unique small nonnegative solution, by monotonicity and the lower bound on $r_g$. In the position amplitudes weighted by $U$ use the local vectors
$$
 f_g(t)=\frac{P_g v-t v}{r_g-t}\quad(g\ne z),\qquad f_z(t)=v.
$$
All have inner product 1 with $v$, so their weighted array lies in $\Pi$. Applying $(I-P_g)-\mu I$ to $f_g(\mu)$ gives $-\mu(1-\mu)v/(r_g-\mu)$ on misses and $(1-\mu)v$ on hits. The weighted average vanishes by the equation. Thus the normalized array is an eigenvector of $\Pi S\Pi$ of eigenvalue $1-2\mu$. Its return amplitude after $m$ steps is
$$
 C_m(\mu)=\cos(2m\arcsin\sqrt\mu).
$$
Indeed if the unit eigenvector is $a$ then $Sa=(1-2\mu)a+\sqrt{1-(1-2\mu)^2}\,a^\perp$ with $a^\perp$ in the kernel of $\Pi$. The involution $S$ fixes the other column of this two-dimensional matrix, so the product is a rotation. The endpoint follows directly.

### Preparing the walk and controlling the error

We specify a nominal $t_0=O(m^{-2})$ and choose $b/(1-b)=t_0\bar D(t_0)$. The ideal normalized array at $t_0$ can be approximated for return-amplitude purposes with a constant number of queries. Its unnormalized squared norm $Z$ is a weighted average of bounded functions of the labels. Its known expectation $Z_0$ is at least 1. Compute each label, rotate an auxiliary system to put the vector $f_g(t_0)$ times a common small factor into a success subspace, then uncompute the label. Choose the factor $\sin(\pi/(4j+2))/\sqrt{Z_0}$ for a sufficiently large fixed integer $j$ to make all local norms at most 1. Reflect $j$ times using the prepared state reflection and success sign flip. In the success/failure plane, multiplying the two reflections changes the initial angle $\beta$ to $(2j+1)\beta$, where $\sin\beta$ is the factor times $\sqrt Z$. Failure probability is therefore $O((Z-Z_0)^2)$ by Taylor expansion near $Z_0$ and boundedness elsewhere. The success direction is unchanged. Preserve the flag, run the walk, undo preparation and project onto the initial state. The failure branch changes the return amplitude by at most twice its probability.

Here and below errors measured in $L^2$ are over the actual random table. A centered average of independent bounded terms has $2j$th moment $O_j(n^{-j})$ for fixed $j$, since terms with an index appearing only once vanish in the expansion. Every fixed moment of $K$ is bounded by expanding into products of distinct hit indicators. These facts imply $\|Z-Z_0\|_4=O(n^{-1/2})$ and the same bound in every fixed moment for $D(t_0)-\bar D(t_0)$ and its first two derivatives (their mean shifts are $O(1/N)$).

On $x$ below a fixed small threshold, monotonicity gives
$$
 |\mu-t_0|\le C(x+t_0|D(t_0)-\bar D(t_0)|).
$$
The probability of the complementary event is smaller than any fixed inverse power of $N$ by the moment bound on $K$. Local vectors are uniformly Lipschitz, so the normalized prepared direction differs from the eigenvector by $O(|\mu-t_0|)$. Its return error is quadratic in this difference because the compression of the powered walk to $\Pi$ acts diagonally on the eigenvector and its orthogonal complement there. This follows by the same rotation argument for an orthonormal eigenbasis of $\Pi S\Pi$. Preparation and direction errors together are $O(1/N)$ in $L^2$.

### Many instances

Take $t_0=b=0$, $m=q-O_\delta(1)$. The equation gives $\mu=x/L+O_{L^2}(N^{-3/2})$ by the moment bounds above. Expanding the cosine gives return amplitude
$$
 R_i=1-\beta K_i+o_{L^2}(q^2/N),\qquad \beta=\frac{2m^2}{nL}.
$$
Indeed the quadratic remainder is $O(m^4\mu^2)$ and has norm $O(m^4/N^2)$. The return projection is a coherent flag, so it may be used before measuring the index.

Choose a target attaining $c_*$. Its number $k$ of supplied occurrences is binomial with mean $p/N$ and variance at most that mean. It tends to infinity in probability. Abstain if there are none. Run the walk uniformly on these $k$ indices. On the return subspace preserve differences between indices and multiply the common direction by $\beta(1/d-u)$, a contraction for large $N$ implemented by a flag rotation. Then measure the index on success. After multiplying by $\sqrt k$ its amplitude is
$$
 R_i-\overline R+\beta(1/d-u)\overline R
 =\beta(1/d-K_i)+o_{L^2}(\beta)
$$
as $k\to\infty$, since the sample mean of $K_i$ has variance $u^2/k$. For finite $k$ the extra error is $O_{L^2}(\beta/\sqrt k)$, so averaging over $k$ is valid. Using $\mathbb E K=u$, $\mathbb E K^2=2u^2$, the score is $(H+o(1))\beta^2$. This gives the sharp many-instance lower bound after taking $\delta\downarrow0$.

### One instance

Take $m=q-\lceil q^{3/4}\rceil$ and $t_0=\sin^2(\pi/(4m))$. Thus $C_m(t_0)=0$. Set
$$
 B_0=\bar D(t_0)+t_0\bar D'(t_0),\quad
 \ell=D(t_0)-\bar D(t_0),\quad
 \beta=\frac{-C_m'(t_0)}{nB_0},\quad
 \gamma=n\beta t_0 .
$$
Here $-C_m'(t_0)=m/\sqrt{t_0(1-t_0)}$, so $\beta\sim4m^2/(\pi nL)$ and $\gamma=O(1)$. The return amplitude is
$$
 R=-\beta K+\gamma\ell+o_{L^2}(q^2/N).
$$
For details, put $h=\mu-t_0$. Taylor expansion of $\mu D(\mu)$ yields
$$
 B_0h=x-t_0\ell+
 O\left(h^2+|h|(|\ell|+t_0|D'(t_0)-\bar D'(t_0)|)\right).
$$
The error in $L^2$ is $O(N^{-3/2}+t_0/N)$ by the fourth moment bounds. Multiply by $O(m^2)$ for the first cosine derivative. The second derivative of $C_m$ is $O(m^4)$ throughout a fixed small interval including zero. To see this put $y=\arcsin\sqrt t$ and differentiate $-2m\sin(2my)/\sin(2y)$ with respect to $t$. For $y\ge1/m$ bound the two quotient terms separately, and for $y<1/m$ use $\sin z=z+O(z^3)$ and $\cos z=1+O(z^2)$ to cancel the linear terms. Thus the second-order error is $O_{L^2}(m^4/N^2+1/N)$. All errors are little-oh of $q^2/N$ in the specified regime.

The empirical fluctuation $\ell$ can exceed $q^2/N$ for slow query growth. It must be removed. Choose a constant $T$ bounding the absolute centered summands defining $\ell$, treating a hit as zero before centering. A compute, controlled rotation and uncompute on uniform positions realizes $\ell/T$ as a real return amplitude. For odd $j$ near $\sqrt q$, alternating the preparation and inverse with reflections about the initial and successful vectors gives return amplitude $\sin(j\arcsin(\ell/T))$ by the same two-dimensional calculation above. Its difference from $j\ell/T$ is bounded by $O(j^3|\ell|^3)$ by Taylor expansion for $|\ell/T|\le1/2$ and a trivial bound outside.

Combine three coherent branches. Give the walk weight $w=(1+\beta/d+\gamma T/j)^{-1}$, a constant return of $+1$ weight $w\beta/d$, and the last return with a minus sign weight $w\gamma T/j$. Prepare and project onto the square roots of these weights. Calls can be padded with known entries and controlled by routing unused branches to them. The overhead $O_\delta(1)+O(j)$ fits in the reserved budget. The linear fluctuation cancels, leaving error $O_{L^2}(j^2N^{-3/2})=o(q^2/N)$. As $w\to1$ the resulting amplitude is $\beta(1/d-K)+o_{L^2}(\beta)$. Its score is $(H+o(1))\beta^2$. Taking $\delta\downarrow0$ gives the one-instance coefficient. All estimates for fixed $\delta$ are uniform over target and alphabet, so averaging the known target is legitimate.

## 5. Numerical verification

The first table evaluates the alphabet factors for small label sets. These are the coefficients in the asymptotic formulas, not scores for fixed small $N$. The directional derivatives give upper and lower bounds on $L_z$ before floating-point roundoff. The explicit small matrices test the secular equation and the auxiliary rotation separately.

The final table uses $N=q^3$ and $m=q-12$. Equal miss separations $r$ make $\ell=-x/(r-t_0)$, so the omitted correction is only $O_{L^2}(1/N)$. One amplification iteration suffices for preparation, costing six queries and six more for its inverse. The compressed walk on the common response coordinate and the orthogonal miss component has matrix
$$
\begin{pmatrix}
 2(1-X)r-1 & 2\sqrt{(1-X)r(1-r)}\\
 2\sqrt{(1-X)r(1-r)} & 1-2r
\end{pmatrix},
\qquad X=b+(1-b)x .
$$
This follows by applying the local sign reflection to the response vector and decomposing along it and perpendicular to it. The eigenvalues are $1-2rX$ and $-1$. The code includes the preparation failure branch as an idle return. In the many-instance columns it averages over $N$ independent selected branches. For the exceptional target, for example, $p=N^3$ supplies at least $N$ such branches with probability tending to one. The reported score there is conditional on having enough branches. Truncating at $K=39$ loses probability at most $1/40!$ by the fortieth falling factorial moment. The scaled error from this tail is below $10^{-39}$ for the displayed grid.

Run `python verify.py` with Python and NumPy. The script checks the mask optimization with upper and lower certificates, the walk against small explicit matrices, and the limiting coefficients with finite-query binomial averages. See `results.txt` for the run. The large calculations use symmetric masks, for which the miss separation probability is constant. They test the actual compressed walk and retain the secondary eigenmode. They test the construction. They do not optimize over all adaptive algorithms. The upper bounds follow from Sections 1–3.

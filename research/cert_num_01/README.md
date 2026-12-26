# CERT-NUM-01: kernel-oriented numerical certificates

Status: CHECKED synthetic BigInt pilot. Lean integration staged, not built. No claims about ECDSA-scale hardness, quantum speedups, or native TRM/LDT dynamics.

## Reproduce

From this directory: `node reference.mjs` (Node 20+; no dependencies). Compare its JSON to reference_receipt.json. The pilot executed the same functions in a JavaScript runtime. Fixed generator seed 20261207, 64 synthetic instances per family. The instance is evaluator-owned; certificates supply proposed values/bounds. The checker is in-process reference code, not a hardened external certificate parser. No FloatLib or Lean benchmark has run.

## Mathematical contracts

* Dot: integer vectors a,b; packed nonnegative coefficients use offset M=max absolute entry and base B>4 n M^2. Reverse the second vector, extract digit n-1 from product, subtract M(sum(a)+sum(b))+n M^2. All coefficients are <B, so carries cannot cross digit boundaries. Cross-check against scalar exact dot. Dyadic vector scales must be supplied and bound separately for real data.
* Residual: sum (a_i-b_i)^2 <= U. For same-scale dyadics divide by scale squared. This is a squared norm bound, not a probability bound until a normalization and measurement theorem applies.
* Angular: x=n/d in [0,1]; alternating Taylor partial sums S6 <= cos(x) <= S8. Probability p=(1+cos(x))/2, a model-specific interference probability, not a generic quantum event. Candidate rational interval must contain the Taylor enclosure and have width <=0.01. Taylor semantics require a Lean theorem; exact rational polynomial comparisons alone are finite checks. The supplied interval endpoints are rounded outward to denominator 2^20.
* Spectral: real symmetric integer A, positive target mu and upper bound L. Every Gershgorin row interval lies inside [mu,L]. Therefore mu I <= A <= L I; actual Lean bridge is pending. For scaled matrices divide bounds by the common positive scale. A positive lower bound is conservative; SPD matrices can fail this sufficient condition.
* Affine: F(x)=(Ax+b)/d over R^n, d>0; q integer in [0,d), ||A||_infty<=q. With center c and R>=0, check ||Ac+b-dc||_infty <= (d-q)R. The infinity ball maps into itself and F has contraction factor q/d. Banach gives unique fixed point in the ball and residual/(1-q/d) bound. This is an exact affine fixture; general nonlinear TRMs require an invariant region and certified derivative bound over the entire region. A sampled Jacobian is insufficient.

## Upstream isolation

SymLean: 27d1ee4cf3ecfca6255ab19679a7850be10caa10
FloatLib: cae852a3ad458573386ec4574c0a46960fb5ac30
Mathlib: fc4f59e577feb1a4956671bc04ac18aaaf8cd842

Both upstream toolchains are Lean v4.36.0. The pinned SymLean manifest records exactly this FloatLib and Mathlib revision. The nested workspace declares the three exact commits and selects kernel certificates. On first setup resolve and audit all transitive manifest entries, then commit the generated lockfile. Do not migrate the MathCan root toolchain. The smoke file contains only a documented upstream tactic example and a finite arithmetic check. They have not been compiled.

## Gate

See AGENT.md for the next execution tranche. Keep empirical timing, finite verification, kernel proofs and general theorem claims separate. For each real fixture retain original bytes, SHA256, domain, scale, dimensions, exact conversions, candidate, kernel receipt, and rejection outcomes. The current pilot has correlated generator/checker code and targets fixed by the evaluator; its 320 rejected paired mutations are a smoke test, not a statistical false-accept estimate. Some target mutations exercise binding rather than mathematical invalidity. 

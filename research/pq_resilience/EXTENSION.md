# PQR-07/08 extension receipt

## PQR-07: upstream Nova commitment options

Source: https://github.com/microsoft/Nova (upstream README reviewed 2026-11-30, mutable branch; commit pin still required). The documented implementation uses elliptic-curve cycles (Pallas/Vesta, BN254/Grumpkin, secp/secq). Its evaluation options are Pedersen + IPA, HyperKZG and Mercury. HyperKZG and Mercury require powers-of-tau setup material. Each option needs an explicit curve-hardness and commitment binding review; the choice of setup-free IPA does not remove the curve dependency. This is a documentation-level inventory, not a source-code audit or a claim about which option SatsHedgeZero uses. A transparent STARK proof that is accepted only through a curve-based wrapper inherits the wrapper's security assumptions; separately enforce direct transparent verification if that is the intended security boundary.

## PQR-08: successive-failure replay

Run from research/pq_resilience: python migration_multi.py ; python -m unittest -v.

Synthetic cohorts: 60,000 EC, 40,000 lattice, zero hash. Fixed capacity 4,219 moves per modeled day; lexicographic allocation, no foresight, no migration from compromised cohorts. Lattice fails on day 2 and EC on day 5 (zero-indexed). Exposure: 40,000 then 78,905; 21,095 units reach the hash destination. If hash fails on day 8, exposure reaches 100,000. This demonstrates sensitivity to policy allocation, schedule and destination failure; it is not a forecast. Units are counts, not BTC, and exposure is not theft. Allocation is deliberately simple; adaptive priorities and actual transaction policy remain open.

Local replay: 11 test methods passed (7 baseline + 4 extension). No Lean toolchain installed in the local environment. Lean verification remains pending.

# PQ-RESILIENCE: PQR-01–08

Status: exploratory, 2026-11-30. All lattice-break scenarios are conditional; the two cited papers do not establish an attack on ordinary LWE. No live keys, production transactions or deployment changes.

## Replay
```sh
cd research/pq_resilience
python -m unittest -v
python pqr.py
python bench_openssl.py  # OpenSSL 3.5 with ML-DSA/SLH-DSA required
cd ../..
lake env lean MathCan/PQResilience.lean
```

Python tests passed locally (7 test methods). Lean source supplied; kernel replay pending. The measured OpenSSL receipt is specific to the execution environment and includes process startup; reruns need not match timings.

## PQR-01 — sample interface

Gupte's smooth-modulus vector DCP/EDCP result (https://arxiv.org/abs/2611.18857) explicitly leaves the LWE reduction's sample gap unresolved. Boucher, Fouque and Shen (https://arxiv.org/abs/2609.34996) face an analogous approximate-state bottleneck for cyclotomic cosets. The exact arithmetic oracle models supply n^a and demand n^b. For n>1 the count gate is equivalent to a>=b. The illustrative n=256, a=3, b=8 gives supply 16,777,216 and demand 18,446,744,073,709,551,616. These are toy exponents, not estimates from the papers. If each independent state is within trace distance epsilon of the target, the tensor-product trace-distance upper bound is min(1,m epsilon), by a telescoping triangle inequality and invariance under tensoring a density operator. Passing both gates is a necessary resource check under these assumptions; it does not establish reduction correctness, independent states, or cryptanalytic feasibility. Next: a source-specific parameter/interface audit, including modulus and state-preparation success.

## PQR-02 — dependency inventory

The dependency table models sufficient failure events with explicit names. ML-KEM key recovery does not imply ML-DSA signing-key recovery in this model; the latter and Module-SIS forgery are distinct events. Ring-LWE FHE, Schnorr, hash-based signatures and proof commitments use separate failure labels. Scope depends on exact distributions and constructions. Source anchors: https://csrc.nist.gov/pubs/fips/203/final and https://csrc.nist.gov/pubs/fips/204/final.

## PQR-03 — hybrid authorization

For independent signature key generation, require both signatures over the identical canonical message (including domain, version, chain, transaction digest, policy and both public keys). Given a successful EUF-CMA forgery of the hybrid on a previously unsigned message, a reduction against either surviving constituent samples the other key itself, forwards signing queries for its challenge key and supplies the other signatures. Projection of the accepted forgery yields a forgery for that constituent with the same success probability. This assumes well-formed key registration, no cross-protocol oracle access, and the standard EUF-CMA game; quantum oracle models need separate analysis. Multi-path authorization survives a compromise set F iff each path has at least one required credential outside F, in the idealized model. A legacy-only fallback defeats an AND policy. Lean lemmas cover the Boolean and deadline skeleton only.

## PQR-04 — signature bandwidth and actual CLI pilot

Signature bytes: BIP340 64; SHRINCS draft 548–4619, fallback 5777; SLH-DSA small variants 7856/16224/29792. Sources: https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki ; https://github.com/SHRINCS/shrincs-bip/blob/main/SHRINCS.md ; https://csrc.nist.gov/pubs/fips/205/final . SHRINCS is experimental, with unfinished security analysis; parameter sets have different security margins. Capacity assumes 400 WU fixed overhead plus signature witness bytes at one WU/byte; actual scripts, key data, activation, sigops and other block usage are omitted. The OpenSSL pilot uses fresh synthetic keys, five sign/verify repetitions per algorithm and one modified-message rejection. The raw SHA proxy is not a verification benchmark. No SHRINCS implementation was benchmarked.

## PQR-05 — signer state safety

Finite search: two signing slots and two messages, at most seven transitions. Guarded model explores 42 states with no observed cross-message reuse; unsafe model explores 92 and exhibits reserve0, emit, restore0, reserve1, emit. The durable monotonic floor is assumed independent of rollback; stale state forces fallback-only. Reserve must persist before release, and reservations are serialized. The state machine has no concrete disk, hardware counter, or multi-device concurrency refinement yet. Invariant: every newly emitted primary signature was reserved at an index at least the prior floor, which strictly increases on reservation. Crashes discard pending work and never decrease the floor.

## PQR-06 — conditional settlement

A toy HTLC has redeem before deadline if receiver authorization and preimage predicate hold, refund at/after deadline if sender authorization holds. Exhaustive 24 input cases: 2 redeem, 8 refund, 14 reject. This abstracts chain time and preimage verification; it provides no DLC adaptor signature, oracle attestation, privacy, or Lightning compatibility proof. A future design must bind contract, outcome, participants, chain and expiry; ensure oracle equivocation cannot authorize contradictory spends; test timelock/reorg and fee races. Do not deploy this abstract HTLC.

## PQR-07 — proof system dependency inventory

A transparent STARK has hash commitment and FRI soundness failure events. An elliptic-curve wrapped STARK adds a wrapper failure event; Nova with a curve commitment has a separate curve-commitment event. This is a schematic dependency map, not an audit of concrete library versions, transcripts, Fiat–Shamir security, fields, recursion, or zero knowledge. A wrapper-only compromise affects the wrapped path in the model. Next: source-pin specific versions and inventory public verification and proof aggregation.

## PQR-08 — migration capacity

Synthetic queue: 100,000 units, one four-million-WU block allocation per modeled day, failure at start of day five, ten days. The failure exposes all still-unmigrated units; exposure is recorded permanently and is not theft. The 64-byte Schnorr row is a capacity-only comparator, not a valid post-ECDLP destination. A one-failure toy, not a fee market or multi-failure chain simulation. Next: multiple asset cohorts, separate exposure clocks, multiple failure events, deadline priorities, block competition, and reorg/authorization constraints.

## Implementation implications

TradeLayer: enumerate all withdrawal and upgrade paths, require a surviving credential on every path, test emergency controls. SatsHedgeZero: audit DLC and FROST dependencies, evaluate alternative conditional settlement on synthetic data; require explicit enforceability and oracle-equivocation proofs before claiming equivalence. Bitcoin migration: treat BIP proposals as proposals; do not assume opcode availability or consensus activation. No companion repos modified in this pilot.

## Evidence boundaries

THEOREM: conditional hybrid reduction and elementary sample bound above. CHECKED: finite Python replay and OpenSSL CLI measurements. LEAN-PENDING: six auxiliary lemmas. OPEN: cryptanalytic sample gap, production signer storage, actual PQ DLC, concrete proof-system audit, multi-failure migration and consensus deployment.

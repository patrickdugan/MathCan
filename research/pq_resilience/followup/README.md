# PQR-09–12: signer and proof resilience follow-up

Research only. The SHRINCS draft and implementations are experimental; no real funds, wallets, or deployments were used. The pinned upstream reference code was inspected but could not be executed in the local sandbox because GitHub DNS/network access is unavailable. CI is the first real reference benchmark gate. No production-grade signer or Bitcoin-compatible PQ DLC is claimed.

## PQR-09 — SHRINCS reference benchmark

Reference pin: https://github.com/SHRINCS/shrincs-bip/tree/fdf8a5be0dcc5e19806b4b4b04a1a0e4b212ebd6 . Exact file blob: 4081dcd0114617f4d8ce3857dbb37067fa1adff9 (impl/shrincs.py).
The harness checks the Git blob hash before importing. It samples all five primary slots of an unbalanced depth-four key and four slots of a balanced depth-two key, then exercises exhaustion and authority-loss fallback. Distinct synthetic keys and messages; primary slots are durably reserved once. Report distinguishes raw sign/verify, allocation and combined wrapper signing/self-verification. Mutation, context binding, truncation and fallback assertions must pass before timings can be used. These reference timings will not represent optimized native code.

Separate older implementation: https://github.com/BlockstreamResearch/shrincs-cpp/blob/7643d9530c568f8671b21b9502e51bd9722b2e8d/cpb.md . Its upstream i5-10300H verification measurements report SHRINCS_B at q=1: 324 B, 806760 cycles; q=100: 1908 B, 896760 cycles; stateless: 2568 B, 1753944 cycles. Those profiles differ from the BIP draft and are not our measurements. The pinned C++ benchmark is separately runnable in CI; do not pool or compare its sizes as though the wire formats matched.

## PQR-10 — signer persistence contract

The tested single SQLite allocator uses BEGIN IMMEDIATE, synchronous=FULL, WAL, independent key identities, durable reservation before disclosure and no reset API. The same authority serves all signer devices. Local wallet backups never own the counter. Missing authority, unknown key and exhaustion use stateless signing; a failed primary signature burns its slot. Eight local regression tests cover both persistence and settlement; concurrent allocator requests=80, slots=64 unique, 16 exhaustion results. A child exits immediately after committing a reservation and the next reservation is 1. A restored clone of the *authority* reissues slot 0: the negative control is deliberately retained.

Production gate: use a linearizable reserve(key_id, namespace, capacity) service with an independently anchored monotonic counter or an audited HSM that performs allocation and signing together. A high-water record outside the wallet and outside every authority snapshot must advance durably before the signature leaves the secure boundary; ambiguous operations consume slots. Exclusive provisioning and key rotation must not reset the namespace for an existing public key. Never replicate a stateful secret into independent authorities; verify attested identity and prevent stale-follower/split-brain writes. Loss of trust in continuity must disable the primary path permanently for that key, with stateless-only recovery. Require authenticated requests, rate limits, access control, secure RNG/secret storage, fault injection at each persistence boundary, disk power-loss testing, device clone/rollback testing, denial-of-service review, and independent security audit before deployment. The SQLite fixture is not that service. No claim of physical power-loss or rollback resistance.

## PQR-11 — transparent hash-signature outcome settlement

Event commits to the ordered oracle public-key fingerprints, outcomes, quorum, and fault bound. An immutable contract commits to chain, funding outpoint, destination identifiers, payout table, exact fee and timeout. An ideal covenant verifies the exact spend and q independently valid oracle certificates on the canonical event/outcome message before the deadline; at/after timeout it accepts the precommitted refund. No real Bitcoin script or transaction is generated. Quorum safety: for n members and q signatures, any two quorums intersect in at least 2q-n members. If at most f members equivocate and 2q>n+f, their intersection contains an honest member, so conflicting certificates are impossible assuming each honest member signs one outcome per event. Liveness under f unavailable members requires q<=n-f. The pilot n=4, q=3, f=1 satisfies both. Honest durable one-outcome signing, event-identity governance and authenticated registration remain assumptions; quorum does not establish price correctness. Public oracle attestations are reusable across contracts referencing the same event.

Local OpenSSL 3.5.5 demo uses fresh synthetic SLH-DSA-SHA2-128s keys, q=3, 23,568 signature bytes, 905.977 ms signing total, 17.789 ms verification of a valid quorum. All five result flags passed; receipt includes process startup, excludes key generation, no optimized or consensus timings. Tests use HMAC only as a deterministic interface fixture; the separate demo uses actual public-key signatures. Future work: audited verifier, exact Bitcoin transaction serialization and sighash binding, covenant/opcode availability and script resource limits, reorg/deadline and fee bump races, oracle anti-equivocation storage, fraud proofs, and Lightning unilateral enforceability. This construction discloses outcome certificates and relies on an ideal covenant; it is not a private adaptor-signature replacement. A preimage-only HTLC does not turn an arbitrary PQ signature into an adaptor signature.

## PQR-12 — concrete source inventory

Eight files and their blob IDs are pinned in proof_pins.json. All eight blob IDs and all specified anchors matched connector-fetched source at the pinned commits. The replay script independently checks local Git checkout HEAD, recomputed blob hash and source anchors. Source inspection only, not a formal security audit or runtime test of those libraries.
- Nova: Pedersen uses EC multiscalar commitments; HyperKZG/Mercury use curve commitments/evaluation, with Mercury's explicit pairing check. Treat these paths as failing the PQ gate even when the transcript is hash based.
- Plonky3: STARK verification delegates to configured PCS and challenger; FRI is generic over the commitment backend. Review concrete instantiation, digest lengths, transcript/QROM security, query/grinding and field parameters, recursion, and wrapper routes.
- RISC Zero: Groth16 receipt calls the BN254 verifier. Succinct receipt selects a hash suite, validates control inclusion and calls ZKP verification. Require explicit receipt-type allowlist and pinned acceptable suites, control roots and recursion config; reject EC wrappers under PQ policy. No conclusion about complete PQ soundness from hash usage alone.

### SatsHedgeZero application-specific inspection

Pinned source: https://github.com/patrickdugan/SatsHedgeZero/tree/a852b320f0a9940b6ba23607537f4e4192197979 .
- [DLC implementation](https://github.com/patrickdugan/SatsHedgeZero/blob/a852b320f0a9940b6ba23607537f4e4192197979/crates/shz-dlc/src/lib.rs), blob 78b1bdc7b6cdb8befde55312b855205282f53c5a, lines 254–337: Schnorr adaptor signing, verification, completion use secp256k1 group points/scalars. A hash certificate alone does not unlock the existing path.
- [Oracle module](https://github.com/patrickdugan/SatsHedgeZero/blob/a852b320f0a9940b6ba23607537f4e4192197979/crates/shz-oracle/src/lib.rs), blob 6d5b4780e8f8d92ba1bf570a8f65f9c12a001cba, lines 2–13: FROST, fraud proofs and external relay modules. New PQ oracle certificates need independent equivocation evidence and signed feed migration; audit actual feed verifier implementations separately.
- [Nova/BitVM module](https://github.com/patrickdugan/SatsHedgeZero/blob/a852b320f0a9940b6ba23607537f4e4192197979/crates/shz-nova-bitvm/src/lib.rs), blob e577cdc8a3944b9a7bfc5d169365f07de126ea1a, lines 1–25: Secq BIP340 claim binder, external Nova and Groth16 verifier boundary. The crate prepares transcripts; do not equate this with source-auditing the external verifier. Pin lnm-nova and BitVM3 deployments next.
- [Workspace manifest](https://github.com/patrickdugan/SatsHedgeZero/blob/a852b320f0a9940b6ba23607537f4e4192197979/Cargo.toml), blob b4997b94f19a370e4ba24c79d357cf32f911d108: k256 and ed25519-dalek. Inventory each trust boundary, including settlement authorization, oracle feeds, fraud proofs and proof recursion. No SatsHedgeZero code changed.

## Replay

From this directory:
    python -m unittest -v
    python slh_dlc_demo.py
    python bench_shrincs.py --source /path/to/pinned/impl/shrincs.py
    python replay_proof_pins.py --root /path/to/pinned/checkouts

The last command expects microsoft--Nova, Plonky3--Plonky3 and risc0--risc0 subdirectories. The workflow runs tests and archives benchmark/source receipts on PR updates. No independent CI run was observed at the time this note was written.

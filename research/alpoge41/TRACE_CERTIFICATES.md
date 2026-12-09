# ALPOGE-41: compressed sign-partition proof objects

## Format and trust boundary

`trace_checker.mjs` is a standalone JavaScript BigInt checker. It receives the original integer exponential-polynomial terms and a proof object containing two parity lanes. All potentially large integers in the wire format use canonical decimal strings. The proof itself does not contain a replacement input sequence.

Each node consists of a dominance tail (start, sign, dyadic exponent witness), finite sign pieces covering exactly the prefix before the tail, and an optional child proof. The checker reconstructs the parity transformation and the scaled difference using its own polynomial arithmetic. A child is required for a nonsingleton piece and is checked against the reconstructed difference, with multiplicity strictly decreasing. A piece needs a child run covering every edge between its endpoints. Depending on the child's sign, the endpoint rule uses the left endpoint, right endpoint or both. The checker evaluates only these endpoints. Gaps, overlaps, wrong boundaries, malformed decimal encodings, incorrect signs and invalid tail certificates cause rejection. Adjacent equal signs are merged into the returned canonical partition.

Endpoint signs use exact integer arithmetic for small values, same-sign term reasoning when applicable, and outward-rounded dyadic enclosures otherwise. An interval containing zero without collapsing exactly to zero is insufficient to certify a sign. The tail checker uses the sufficient integer inequality from SKOLEM_DOMINANCE.md. The checker imposes term, multiplicity, piece, query, exact-bit and interval-precision limits. These limits are algorithmic caps, not a total memory/time sandbox. The caller must bind the original input and proof to the intended task; changing both is a different task.

## Replay and scope

The deterministic checker self-test was executed in the JavaScript runtime before committing. It passed 325 small sequence fixtures, 10,400 direct sign comparisons, five huge crossing certificates, 2,448 rational enclosure checks and 55 invalid proof/input mutations. There were 1,430 endpoint queries and 1,092 proof nodes across accepted fixtures. The largest crossing (base 2^512) has a 1,588-byte compact JSON proof object excluding the original input, containing four nodes and six finite pieces, with six sign queries: two same-sign and four dyadic. Its crossing integer is independently established by the earlier rational-logarithm replay in SKOLEM_ISOLATION.md.

The self-test constructs proof fixtures separately from the production Python solver. `trace_export.py` exports actual Python isolation results, subdivides the reported runs at child sign boundaries, and compares the independent Node checker's complete returned partitions and decision flags to the original production result. The hosted workflow includes a 49-case integration replay (36 grid, four special and nine huge cases) and the forced-abstention control. The integration code was not executed in the local JavaScript runtime; hosted verification is the gate. The prior CertificateCore Lean audit passed at head 213785966d3a43d6890a8e9882158edb1ccf6797. This new executable checker is not Lean-certified. A complete formal proof of the parity transform, dominance bounds, interval exponentiation and recursive trace soundness remains outstanding.

## Reproduction

From this directory:

    node trace_cli.mjs --self-test > /tmp/trace-checker.json
    diff -u trace_checker_receipt.json /tmp/trace-checker.json
    python3 trace_export.py

No third-party packages are required. The CLI accepts newline-delimited JSON objects with id, terms and proof. Successful responses include the canonical sign partition, decision flags and checker operation counts. Errors reject the corresponding input; the process exits nonzero on rejected proofs. The parsed object is checked, rather than providing canonical JSON byte-level authentication.

## Next gate

Connect the recursive checker to the verified Lean endpoint calculus. Formalize the scaled-difference polynomial transformation and coverage induction, dyadic powering and signed rational summation, and the dominance witness. Keep the trusted arithmetic checker separate from the untrusted search. Use solver-exported traces for a future proof-construction gym with fresh root-disjoint fixtures, including malformed certificates and precision abstentions. The original 41 Alpoge statements remain outside this experiment.

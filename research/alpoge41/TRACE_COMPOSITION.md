# ALPOGE-41: trace composition and binary power enclosures

## Scope and current proof gate

TraceComposition.lean imports the previously checked CertificateCore.lean. It adds seven general theorem declarations and eight concrete acceptance/rejection fixtures. The new proof scripts contain no placeholders or custom axioms. Lean is unavailable in the local runtime; the new declarations require the hosted kernel and 15-report standard-axiom allowlist gate. The prior head d4c10fe26464e46a6f5c31a4d1e558da78ed29ac passed all three hosted workflows (48237837739, 48237846260, 48237846622), including the existing 17-declaration certificate core and Python-to-Node trace integration.

## Half-open coverage and scaled differences

A Segment stores lo, stop and sign, with membership lo <= k < stop. checkCover checks exact contiguity from an initial cursor to the requested stop and excludes empty pieces, gaps, overlaps and overrun. cover_complete states that every requested point lies in an admitted segment. certified_cover_sound composes coverage with the semantic validity of each segment.

For a parent sequence f, scaledDiff f B at k is f(k+1)-B*f(k). A certified child segment covering all edges in the inclusive parent vertex window [a,b] implies the oriented weak step inequality when the orientation agrees with the child sign. child_up establishes this implication. compressed_piece_sound applies the existing endpoint theorem using this child premise instead of scanning the parent interior. It is a composition theorem conditional on the child's semantic validity, not yet an executable recursive checker for the production JSON format. Its endpoint predicate evaluates exact integer sequence values.

The half-open Lean convention differs from the inclusive finite runs on the current wire. The adapter must convert inclusive hi to exclusive hi+1 and bind the child to the actual scaled-difference polynomial transform. Neither that adapter nor recursive soundness of the complete JS checker is proved here.

## MSB-first power trace

PowerState contains exponent and enclosure endpoints. Start at exponent zero with [S,S]. Each PowerStep supplies a checked square enclosure and a bit; a set bit also supplies a checked multiply by the base ratio. The exponent changes from n to 2*n+bit. The existing product_sound theorem is used to propagate the cross-multiplied rational enclosure. checkPower requires positive scale, positive numerator base, denominator base at least as large, a valid initial ratio enclosure, and exact final exponent/endpoints. The intended power_sound theorem composes those arithmetic checks across the trace, using integer powers in its specification without evaluating them in the checker.

This is a reference MSB-first format; the production JavaScript checker currently recomputes powers LSB-first. The two implementations may return different outward bounds. A trace with k's ordinary binary representation uses O(log(k+1)) steps (with one step for k=0 in the test generator). Each step uses one or two rounded products. This is a multiplication-step count, not a bit-complexity or wall-time guarantee.

## Replay

The deterministic JavaScript reference replay was executed in the local JS runtime before committing. It tests the new admission predicates independently of the Lean kernel:

- 244,140 coverage candidates compared against pointwise membership and ordering; 30 accepted, with 68 accepted point memberships checked.
- 4,752 power certificates and 19,584 binary trace steps; each final enclosure checked using direct exact rational cross-products.
- 19,008 deliberately malformed power certificates rejected (wrong exponent, wrong final endpoint, invalid base enclosure, inward square bound).
- Ten endpoint certificates for the five previously established huge crossings, covering the last negative and first positive index of (b+1)^n-2*b^n. All passed the appropriate strict dyadic sign test at scale 2^2048. Across those ten traces there were 1,624 steps; maximum 512 for one endpoint. The crossing indices come from the earlier independent rational logarithm oracle.
- No confirmation split access or training.

From research/alpoge41:

    node composition_replay.mjs > /tmp/composition.json
    diff -u composition_receipt.json /tmp/composition.json

Hosted CI also compiles CertificateCore.lean to a temporary module directory, imports it into TraceComposition.lean and checks the exact new theorem inventory. There is no change to the root Lean project. Root and applicable research AGENTS.md fetches returned 404. Local DNS resolution for alpo.ge and huggingface.co still yielded no addresses.

## Remaining obligations

Formalize original-sequence parity grouping and the polynomial scaled-difference transformation, prove decreasing multiplicity for that representation, bind dyadic signed sums to exact sequence signs, and formalize the dominance certificate. Then implement the recursive coverage checker using these soundness lemmas and verify actual production traces. The new reference power format does not yet certify the existing LSB-first JS code or the huge crossing end-to-end in Lean. Original frontier audits remain at 0/41.

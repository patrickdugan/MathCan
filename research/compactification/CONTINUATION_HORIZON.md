# BPD-INFER-06C: finite horizon versus autonomous recurrent quotient

Companion to [DataGoblin PR #147](https://github.com/MoralityLabAI/DataGoblin/pull/147) and its rank/horizon synthetic experiment. This extends MathCan's ObservableQuotient and DeferredObservability files. The new Init-only declarations establish the generic deterministic result, including the obstruction from present-output collisions, pending the pinned Lean CI check.

Let x ~_H y iff all observations at depths 0 through H coincide. Then x ~_(H+1) y iff their current observations coincide and T(x) ~_H T(y). The finite horizon relation shrinks monotonically. If ~_H and ~_(H+1) coincide, the relation is invariant under T, and equality at horizon H determines all future readouts by induction. Conversely, invariance of ~_H gives stabilization at H+1. An encoder whose fibers equal ~_H then admits a deterministic autonomous compressed transition (on its image). An encoder with smaller fibers can decode the finite trace but may require a separate invariance check.

## Linear algebra corollary (paper-level)

For T(x)=Ax and R(x)=Cx on a finite-dimensional vector space over a field, stack C, CA, ..., CA^H in the observability matrix O_H. An encoder E is linearly sufficient for the trace iff ker(E) is contained in ker(O_H), equivalently row(O_H) is contained in row(E). Hence its minimum linear dimension is rank(O_H). Since the row spaces are nested, equal consecutive ranks imply equal row spaces. Right multiplication by A takes row(O_H) into row(O_(H+1)) and therefore preserves the stabilized space. The abstract theorem above now gives an autonomous quotient. This matrix/rank corollary is a human-readable proof; the Init-only Lean module proves the deterministic equivalence and factorization, not the finite-dimensional rank statements.

## Empirical connection

In DataGoblin's synthetic shift/cycle fixture, five observable carry coordinates suffice through depth 8 after fitting readouts through depth 4. Shorter horizons can fit their readouts and still fail a longer rollout. No claim of native Aleph compression, BPD discovery or global nonlinear dimension follows. Native recurrence must include the token history, per-visit KV state and positional context if those influence future transitions.

Run `lake env lean MathCan/ContinuationHorizon.lean` with the repository's pinned Lean toolchain. Review printed axiom inventory; no sorry/admit intended.

import Init

/-!
PQ-ESCROW-01. A small, source-independent authorization skeleton for
migration of threshold-controlled escrow into a future PQ spending scheme.

This models an abstract verifier's authorization preconditions, not Bitcoin
Script, BIP360 activation, zero-knowledge proof soundness, or PQ signatures.
-/

namespace MathCan.PQEscrow

structure Policy where
  threshold : Nat
  signerCount : Nat
  revoked : Bool
  deriving Repr, DecidableEq

/-- Immutable principal mandate: revocation or insufficient approvals denies. -/
def Permitted (p : Policy) (approvals : Nat) : Prop :=
  p.revoked = false ∧ p.threshold ≤ approvals ∧ approvals ≤ p.signerCount

/-- A revoked escrow cannot authorize a release. -/
theorem revoked_blocks (p : Policy) (approvals : Nat)
    (h : p.revoked = true) : ¬Permitted p approvals := by
  intro hp
  have hn : p.revoked = false := hp.1
  simp [h] at hn

/-- Even a valid future signer cannot lower the original threshold. -/
theorem insufficient_signers_block (p : Policy) (approvals : Nat)
    (h : approvals < p.threshold) : ¬Permitted p approvals := by
  intro hp
  have hmin : p.threshold ≤ approvals := hp.2.1
  omega

/-- Signing sets exceeding the original registered signer membership fail. -/
theorem outsider_approvals_block (p : Policy) (approvals : Nat)
    (h : p.signerCount < approvals) : ¬Permitted p approvals := by
  intro hp
  have hmax : approvals ≤ p.signerCount := hp.2.2
  omega

/-- The control plane may replace signature algorithms while preserving the
    existing authorization threshold and revocation state. -/
def migrate (p : Policy) (proposedThreshold : Nat) : Option Policy :=
  if proposedThreshold = p.threshold then
    some p
  else
    none

theorem migration_preserves_threshold (p next : Policy) (n : Nat)
    (h : migrate p n = some next) : next.threshold = p.threshold := by
  unfold migrate at h
  split at h
  · cases h
    rfl
  · simp at h

theorem migration_preserves_revocation (p next : Policy) (n : Nat)
    (h : migrate p n = some next) : next.revoked = p.revoked := by
  unfold migrate at h
  split at h
  · cases h
    rfl
  · simp at h

theorem threshold_reduction_rejected (p : Policy) (n : Nat)
    (h : n < p.threshold) : migrate p n = none := by
  simp [migrate, Nat.ne_of_lt h]

#print axioms revoked_blocks
#print axioms insufficient_signers_block
#print axioms outsider_approvals_block
#print axioms migration_preserves_threshold
#print axioms migration_preserves_revocation
#print axioms threshold_reduction_rejected

end MathCan.PQEscrow

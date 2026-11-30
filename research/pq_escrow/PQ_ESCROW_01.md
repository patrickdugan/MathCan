# PQ-ESCROW-01: preservation of signer authority

`MathCan/PQEscrow.lean` defines an abstract escrow policy with signer
membership, threshold and explicit revocation. The Lean lemmas prove that
migrating verifier technology cannot reduce the pre-existing threshold and
that revoked or undersigned claims stay unauthorized. It is a **policy
refinement skeleton**, not a proof of BIP360/361 compatibility, Taproot script
soundness, or a real post-quantum cryptosystem.

Proof obligations for future Bitcoin/TradeLayer/UTXO-Ref instantiations:
* bind the UTXO or escrow identity to the original principal and signer set;
* preserve multi-party refund, dispute, timelock and threshold semantics;
* prove the new PQ verifier accepts exactly the authorized transition set;
* prevent recovery mechanisms that recognize historical seed ownership from
  overriding newer contractual claims;
* retain an emergency action under signer loss and chain reorgs.

Run `lake env lean MathCan/PQEscrow.lean`.
Any cross-chain deposit bridge remains a separate trust model; derivatives
liquidations use TradeLayer's existing onchain consensus rules.

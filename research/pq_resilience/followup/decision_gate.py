"""Research fixtures for an external decision authority and a proof-policy gate.

The external authority must be trusted, linearizable and independently
rollback-resistant. SQLite implements durability in a single intact instance
only; it is a fixture, not hardware attestation or a network service.
"""
from contextlib import closing
from dataclasses import dataclass
from pathlib import Path
import hashlib
import os
import re
import sqlite3
from pqr_followup import Event, canonical

class DecisionConflict(Exception):
    pass

def hex32(x):
    return isinstance(x, str) and re.fullmatch(r'[0-9a-f]{64}', x) is not None

class DecisionAuthority:
    """Bind each oracle + globally unique event name to exactly one decision.
    Do not initialize an authority as part of wallet recovery.
    """
    def __init__(self, path):
        self.path = Path(path)

    def connect(self):
        conn = sqlite3.connect(self.path.resolve().as_uri()+'?mode=rw',
                               uri=True, timeout=10, isolation_level=None)
        conn.execute('PRAGMA synchronous=FULL')
        return conn

    @classmethod
    def initialize(cls, path):
        fd=os.open(path, os.O_CREAT|os.O_EXCL|os.O_WRONLY, 0o600)
        os.close(fd)
        a=cls(path)
        with closing(a.connect()) as db:
            db.execute('PRAGMA journal_mode=WAL')
            db.execute('CREATE TABLE members (oracle TEXT PRIMARY KEY)')
            db.execute('CREATE TABLE decisions (oracle TEXT NOT NULL, event TEXT NOT NULL, message BLOB NOT NULL, PRIMARY KEY(oracle,event))')
        return a

    def enroll(self, oracle):
        if not hex32(oracle):
            raise ValueError('oracle fingerprint')
        with closing(self.connect()) as db:
            db.execute('INSERT INTO members VALUES (?)',(oracle,))

    def decide(self, oracle, event, outcome):
        if not isinstance(event,Event) or oracle not in event.oracles:
            raise ValueError('membership')
        message=event.message(outcome)
        # Key by global event identity, not by descriptor hash: a conflicting
        # configuration under the same event name must also be rejected.
        with closing(self.connect()) as db:
            db.execute('BEGIN IMMEDIATE')
            if db.execute('SELECT 1 FROM members WHERE oracle=?',(oracle,)).fetchone() is None:
                raise DecisionConflict('unregistered oracle')
            row=db.execute('SELECT message FROM decisions WHERE oracle=? AND event=?',(oracle,event.name)).fetchone()
            if row is not None and row[0]!=message:
                raise DecisionConflict('event already bound to different decision')
            if row is None:
                db.execute('INSERT INTO decisions VALUES (?,?,?)',(oracle,event.name,message))
            db.execute('COMMIT')
        return message

def attest(authority, oracle, event, outcome, sign, verify):
    """An unavailable or uncertain decision authority blocks ALL signatures.
    Unlike the wallet, stateless cryptography cannot prevent equivocation.
    The signing key must be isolated behind this policy in deployment.
    """
    if authority is None:
        raise DecisionConflict('authority unavailable')
    message=authority.decide(oracle,event,outcome)
    sig=sign(message)
    if not isinstance(sig,bytes) or verify(oracle,message,sig) is not True:
        raise ValueError('signature failed self-verification')
    return sig

@dataclass(frozen=True)
class Profile:
    kind: str
    backend_commit: str
    config_digest: str
    program_digest: str
    verifier_digest: str
    max_proof_bytes: int

    def __post_init__(self):
        if self.kind!='transparent-stark' or not isinstance(self.backend_commit,str) or re.fullmatch(r'[0-9a-f]{40}',self.backend_commit) is None:
            raise ValueError('unsupported backend')
        if not all(hex32(x) and x!='0'*64 for x in (self.config_digest,self.program_digest,self.verifier_digest)):
            raise ValueError('unpinned profile')
        if type(self.max_proof_bytes) is not int or not 1<=self.max_proof_bytes<=16_000_000:
            raise ValueError('proof size limit')

    def id(self):
        return hashlib.sha256(b'PQR-PROFILE/v1\0'+canonical([
            self.kind,self.backend_commit,self.config_digest,self.program_digest,
            self.verifier_digest,self.max_proof_bytes])).hexdigest()

@dataclass(frozen=True)
class Receipt:
    profile_id: str
    kind: str
    claim_digest: str
    proof: bytes

class ProofGate:
    """No default profile. Audit approval is out-of-band, via trusted config.
    Callback is the actual pinned verifier, never supplied by the receipt.
    """
    def __init__(self, approved=()):
        from types import MappingProxyType
        routes={}
        for profile, verifier in approved:
            if type(profile) is not Profile or not callable(verifier):
                raise ValueError('invalid route')
            key=profile.id()
            if key in routes:
                raise ValueError('duplicate route')
            routes[key]=(profile,verifier)
        self._routes=MappingProxyType(routes)

    def accepts(self, expected_claim, receipt):
        if type(receipt) is not Receipt or not hex32(expected_claim) or not hex32(receipt.profile_id):
            return False
        route=self._routes.get(receipt.profile_id)
        if route is None:
            return False
        profile, verifier=route
        if receipt.kind!=profile.kind or receipt.claim_digest!=expected_claim or type(receipt.proof) is not bytes or not 0<len(receipt.proof)<=profile.max_proof_bytes:
            return False
        try:
            # Verifier must cryptographically bind proof to the expected
            # statement and fixed profile. Receipt metadata is not evidence.
            return verifier(profile,expected_claim,receipt.proof) is True
        except Exception:
            return False

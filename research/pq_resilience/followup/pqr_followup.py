"""Research-only persistence and transparent oracle settlement model."""
import hashlib, json, sqlite3, re
from contextlib import closing
from dataclasses import dataclass


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False).encode('ascii')


def digest(domain, obj):
    return hashlib.sha256(domain + b'\0' + canonical(obj)).hexdigest()


class Authority:
    """Single authoritative SQLite allocator. Its disk must never roll back.
    Provision once, independently of wallet restoration. No reset API.
    SQLite alone cannot protect against restoration of the authority itself.
    """
    def __init__(self, path):
        self.path = str(path)

    def connect(self):
        # mode=rw prevents accidental reconstruction of missing authority.
        from pathlib import Path
        db = sqlite3.connect(Path(self.path).resolve().as_uri()+'?mode=rw', uri=True, timeout=10, isolation_level=None)
        db.execute('PRAGMA synchronous=FULL')
        return db

    @classmethod
    def initialize(cls, path):
        import os
        fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
        os.close(fd)
        a = cls(path)
        with closing(a.connect()) as db:
            db.execute('PRAGMA journal_mode=WAL')
            db.execute('CREATE TABLE keys (id TEXT PRIMARY KEY, next INTEGER NOT NULL, cap INTEGER NOT NULL, CHECK(next>=0 AND next<=cap))')
        return a

    def provision(self, pub, capacity):
        if type(capacity) is not int or not 0 <= capacity < 2**63:
            raise ValueError('capacity')
        with closing(self.connect()) as db:
            db.execute('INSERT INTO keys VALUES (?,0,?)', (hashlib.sha256(pub).hexdigest(), capacity))

    def reserve(self, pub):
        with closing(self.connect()) as db:
            db.execute('BEGIN IMMEDIATE')
            kid = hashlib.sha256(pub).hexdigest()
            row = db.execute('SELECT next,cap FROM keys WHERE id=?',(kid,)).fetchone()
            if row is None or row[0] == row[1]:
                db.execute('ROLLBACK'); return None
            slot = row[0]
            db.execute('UPDATE keys SET next=next+1 WHERE id=?',(kid,))
            db.execute('COMMIT')  # Never disclose slot before durable commit.
            return slot


def safe_sign(authority, backend, pub, secret, message, context):
    """Backend has key binding, sign(message,ctx,sk,index,None), verify.
    A failed reservation or exhausted counter uses stateless mode. Failed
    primary signing burns the reserved index and never retries that index.
    """
    if backend.shrincs_pubkey_from_seckey(secret) != pub:
        raise ValueError('key mismatch')
    try:
        slot = authority.reserve(pub) if authority is not None else None
    except (sqlite3.Error, OSError):
        slot = None
    sig = backend.shrincs_sign(message,context,secret,slot,None)
    if sig is None or not backend.shrincs_verify(message,sig,context,pub):
        raise RuntimeError('signature failure; reservation burned')
    return sig


def ident(s):
    return isinstance(s,str) and re.fullmatch(r'[A-Za-z0-9:_./-]{1,128}',s) is not None


def amount(x):
    return type(x) is int and 0 <= x <= 21_000_000*100_000_000


@dataclass(frozen=True)
class Event:
    name: str
    outcomes: tuple
    oracles: tuple  # ordered public-key fingerprints
    q: int
    f: int

    def __post_init__(self):
        n=len(self.oracles)
        if (type(self.outcomes) is not tuple or type(self.oracles) is not tuple
            or not ident(self.name) or not self.outcomes or len(set(self.outcomes))!=len(self.outcomes)
            or not all(ident(x) for x in self.outcomes) or len(set(self.oracles))!=n
            or not all(isinstance(k,str) and re.fullmatch(r'[0-9a-f]{64}',k) for k in self.oracles)
            or type(self.q) is not int or type(self.f) is not int or not 0<=self.f<n
            or not 1<=self.q<=n-self.f or 2*self.q<=n+self.f):
            raise ValueError('invalid event/quorum')

    def message(self,outcome):
        if outcome not in self.outcomes: raise ValueError('outcome')
        return b'PQR-DLC-ORACLE/v1\0'+canonical([self.name,self.outcomes,self.oracles,self.q,self.f,outcome])


@dataclass(frozen=True)
class Contract:
    chain: str
    outpoint: str
    event: Event
    timeout: int
    value: int
    payouts: tuple  # (outcome, amount_a, amount_b, fee)
    refund: tuple   # (amount_a, amount_b, fee)
    destinations: tuple

    def __post_init__(self):
        if (type(self.payouts) is not tuple or not all(type(p) is tuple and len(p)==4 for p in self.payouts)
            or type(self.refund) is not tuple or type(self.destinations) is not tuple
            or not ident(self.chain) or not ident(self.outpoint) or type(self.timeout) is not int or self.timeout<0
            or not amount(self.value) or self.value==0 or len(self.destinations)!=2 or len(set(self.destinations))!=2
            or not all(ident(x) for x in self.destinations) or tuple(p[0] for p in self.payouts)!=self.event.outcomes):
            raise ValueError('contract')
        for row in [p[1:] for p in self.payouts]+[self.refund]:
            if len(row)!=3 or not all(amount(x) for x in row) or sum(row)!=self.value:
                raise ValueError('payout conservation')

    def transaction(self,outcome):
        row=self.refund if outcome is None else dict((p[0],p[1:]) for p in self.payouts)[outcome]
        return (self.chain,self.outpoint,tuple(zip(self.destinations,row[:2])),row[2])

    def accepts(self,height,tx,outcome,certificates,verify):
        # Ideal covenant: trusted immutable contract enforces exact transaction.
        if type(height) is not int or height<0: return False
        if height>=self.timeout:
            return outcome is None and tx==self.transaction(None) and not certificates
        if outcome not in self.event.outcomes or tx!=self.transaction(outcome): return False
        if not isinstance(certificates,dict) or not set(certificates)<=set(self.event.oracles): return False
        msg=self.event.message(outcome)
        try:
            return sum(isinstance(s,bytes) and verify(k,msg,s) is True for k,s in certificates.items())>=self.event.q
        except (ValueError, OSError):
            return False

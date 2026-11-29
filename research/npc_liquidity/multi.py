"""Finite, exact cache oracle with signed compute balances and unit-size entries.

At each query, keep any subset of the existing cache, optionally admit/use the
requested certificate, and pay rent per resident certificate. No prefetch.
Admission precedes settlement; the reserve is relative to ordinary solving.
"""
from dataclasses import dataclass
from itertools import combinations
from typing import Sequence


@dataclass(frozen=True)
class Certificate:
    setup: int
    rent: int = 0

    def __post_init__(self):
        if min(self.setup, self.rent) < 0:
            raise ValueError("negative certificate cost")


@dataclass(frozen=True)
class Request:
    key: int
    ordinary: int
    compact: int

    def __post_init__(self):
        if min(self.key, self.ordinary, self.compact) < 0:
            raise ValueError("negative request field")


@dataclass(frozen=True)
class Action:
    resident: frozenset[int]
    use: bool


def actions(cache: frozenset[int], key: int, capacity: int):
    for pool, use in ((cache, False), (cache | {key}, True)):
        for size in range(min(capacity, len(pool)) + 1):
            for kept in combinations(sorted(pool), size):
                resident = frozenset(kept)
                if not use or key in resident:
                    yield Action(resident, use)


def _validate(requests, certificates, capacity, reserve):
    if min(capacity, reserve) < 0:
        raise ValueError("negative capacity or reserve")
    if any(q.key >= len(certificates) for q in requests):
        raise ValueError("unknown certificate")


def _step(q, certs, cache, net, action, capacity, reserve):
    keep, use = action.resident, action.use
    if len(keep) > capacity or not keep <= cache | ({q.key} if use else set()):
        return None
    if use and q.key not in keep:
        return None
    setup = certs[q.key].setup if use and q.key not in cache else 0
    if reserve + net < setup:
        return None
    gain = q.ordinary - q.compact if use else 0
    value = net - setup + gain - sum(certs[k].rent for k in keep)
    return value if reserve + value >= 0 else None


def score(requests: Sequence[Request], certificates: Sequence[Certificate],
          plan: Sequence[Action], *, capacity: int, reserve: int) -> int | None:
    _validate(requests, certificates, capacity, reserve)
    if len(requests) != len(plan):
        raise ValueError("plan length differs from workload")
    cache, net = frozenset(), 0
    for q, a in zip(requests, plan):
        value = _step(q, certificates, cache, net, a, capacity, reserve)
        if value is None:
            return None
        cache, net = a.resident, value
    return net


def optimum(requests: Sequence[Request], certificates: Sequence[Certificate],
            *, capacity: int, reserve: int) -> int:
    """Offline exact DP. At equal cache states, retain maximal solvent net."""
    _validate(requests, certificates, capacity, reserve)
    best = {frozenset(): 0}
    for q in requests:
        nxt = {}
        for cache, net in best.items():
            for a in actions(cache, q.key, capacity):
                v = _step(q, certificates, cache, net, a, capacity, reserve)
                if v is not None and (a.resident not in nxt or v > nxt[a.resident]):
                    nxt[a.resident] = v
        best = nxt
    return max(best.values())


def greedy(requests: Sequence[Request], certificates: Sequence[Certificate],
           *, capacity: int, reserve: int) -> tuple[Action, ...]:
    """Causal immediate-gain policy; ties retain more entries, then key order."""
    _validate(requests, certificates, capacity, reserve)
    plan = []
    cache, net = frozenset(), 0
    for q in requests:
        candidates = []
        for a in actions(cache, q.key, capacity):
            v = _step(q, certificates, cache, net, a, capacity, reserve)
            if v is not None:
                candidates.append((v, len(a.resident), tuple(sorted(a.resident)), a.use, a))
        net, _, _, _, chosen = max(candidates, key=lambda x: x[:4])
        cache = chosen.resident
        plan.append(chosen)
    return tuple(plan)

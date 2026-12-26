"""Exact synthetic computational-liquidity oracle; costs are integer units.

One certificate is either resident or absent. Each query chooses to bypass
(evict, pay ordinary cost) or use the certificate (pay compact cost plus
retention, and setup on admission). Savings are relative to ordinary solving.
Setup is charged before query savings; all other query costs settle at the
query boundary. This is a discrete accounting model, not runtime telemetry.
"""
from dataclasses import dataclass
from itertools import accumulate
from typing import Sequence


@dataclass(frozen=True)
class Query:
    ordinary: int
    compact: int

    def __post_init__(self):
        if min(self.ordinary, self.compact) < 0:
            raise ValueError("negative cost")


def minimum_reserve(savings: Sequence[int]) -> int:
    reserve = 0
    for s in reversed(savings):
        reserve = max(0, reserve - s)
    return reserve


def prefix_oracle(savings: Sequence[int]) -> int:
    return -min(accumulate(savings, initial=0))


def _transition(q: Query, active: bool, use: bool, net: int,
                setup: int, retention: int, reserve: int) -> int | None:
    if not use:
        return net
    admission = 0 if active else setup
    if reserve + net < admission:
        return None
    next_net = net - admission + q.ordinary - q.compact - retention
    return next_net if reserve + next_net >= 0 else None


def _validate(setup: int, retention: int, reserve: int) -> None:
    if min(setup, retention, reserve) < 0:
        raise ValueError("negative setup, retention or reserve")


def score_actions(queries: Sequence[Query], actions: Sequence[bool], *,
                  setup: int, retention: int, reserve: int) -> int | None:
    _validate(setup, retention, reserve)
    if len(queries) != len(actions):
        raise ValueError("action count must match query count")
    active = False
    net = 0
    for q, use in zip(queries, actions):
        next_net = _transition(q, active, use, net, setup, retention, reserve)
        if next_net is None:
            return None
        net, active = next_net, use
    return net


def optimal_savings(queries: Sequence[Query], *, setup: int,
                    retention: int, reserve: int) -> int:
    """Offline optimum in two states; larger balance dominates at equal state."""
    _validate(setup, retention, reserve)
    best = {False: 0}
    for q in queries:
        nxt: dict[bool, int] = {}
        for active, net in best.items():
            for use in (False, True):
                value = _transition(q, active, use, net, setup, retention, reserve)
                if value is not None and (use not in nxt or value > nxt[use]):
                    nxt[use] = value
        best = nxt
    return max(best.values())


def greedy_actions(queries: Sequence[Query], *, setup: int,
                   retention: int, reserve: int) -> tuple[bool, ...]:
    """Causal baseline: admit/use only for a strictly positive immediate gain."""
    _validate(setup, retention, reserve)
    actions = []
    active, net = False, 0
    for q in queries:
        use_net = _transition(q, active, True, net, setup, retention, reserve)
        use = use_net is not None and use_net > net
        actions.append(use)
        if use:
            assert use_net is not None
            net = use_net
        active = use
    return tuple(actions)

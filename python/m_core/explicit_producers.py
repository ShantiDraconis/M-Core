"""Explicit, provenance-preserving producers for MCNF.
Research sidecar: not a certificate for any open mathematical problem.
Run: python python/m_core/explicit_producers.py
"""
from dataclasses import dataclass
from fractions import Fraction
from math import isfinite
import re

@dataclass(frozen=True)
class RatioObstruction:
    numerator: Fraction
    denominator: Fraction
    cause: str

def ratio(g, h):
    g, h = Fraction(g), Fraction(h)
    if h:
        return g / h
    return RatioObstruction(g, h, "zero_over_zero" if not g else "nonzero_over_zero")

@dataclass(frozen=True)
class NoPrecedingLevel:
    requested_level: int
    reason: str = "first_level_has_no_predecessor"

@dataclass(frozen=True)
class FourierExpression:
    modulus: int
    terms: tuple  # (rational coefficient, exponent of exp(-2*pi*i/modulus))

def distribution(n):
    if not isinstance(n, int) or not 1 <= n <= 6:
        raise ValueError("finite reference producer: levels 1 through 6")
    prev = ()
    for k in range(1, n + 1):
        mod = 3**k
        L = 2 * 3**(k - 1)
        if k == 1:
            q = [Fraction(1), Fraction(0)]
        else:
            dl = {pow(2, l, mod//3): l for l in range(L//3)}
            q = []
            for m in range(L):
                x = (pow(2, m, mod)-1)//3
                q.append(prev[dl[x]] if m%2 == 0 and x%3 else Fraction(0))
        # Exact cyclic solution; compute the first component, then walk backwards.
        p = [Fraction(0)] * L
        p[0] = sum((q[a % L] * 2**(L-a) for a in range(1,L+1)), Fraction(0))/(2**L-1)
        for l in range(L-1,0,-1):
            p[l] = (q[(l+1)%L] + p[(l+1)%L])/2
        assert all(2*p[l] == q[(l+1)%L]+p[(l+1)%L] for l in range(L))
        assert sum(p) == 1 and min(p) >= 0
        prev = tuple(p)
    return prev

def fourier(n, xi):
    mod = 3**n
    return FourierExpression(mod, tuple((p, xi*pow(2,l,mod)%mod)
        for l,p in enumerate(distribution(n))))

def preceding_distribution(n):
    if not 1 <= n <= 6:
        raise ValueError("unsupported level")
    return NoPrecedingLevel(n) if n == 1 else distribution(n-1)

def preceding_spectrum(n, xi):
    if not 1 <= n <= 6:
        raise ValueError("unsupported level")
    return NoPrecedingLevel(n) if n == 1 else fourier(n-1, xi)

def spectral_max_expression(n):
    if not 1 <= n <= 6:
        raise ValueError("unsupported level")
    # Lazy exact expression: max of moduli of Fourier sums at unit frequencies.
    return {"operator":"max_abs_fourier", "modulus":3**n,
            "frequency_condition":"xi mod 3 != 0",
            "distribution":[str(p) for p in distribution(n)]}

def terminal_root_state(summary):
    """Read an existing audit, never issue a certificate or invent a hash."""
    gates = summary["LINES_GREEN"]
    closed = summary["CLOSED_MATH"] is True
    universal = summary["UNIVERSAL_GREEN"] is True
    value = summary.get("FINAL_ROOT")
    if universal and closed and gates == "7/7" and isinstance(value,str) and re.fullmatch("[0-9a-f]{64}", value):
        return {"state":"reported_root_present","sha256":value,
                "verification":"requires independent audit of source report"}
    return {"state":"terminal_root_not_issued","algorithm":"SHA-256",
            "lines_green":gates,"closed_math":closed,"universal_green":universal,
            "reason":"missing verified gates or valid terminal hash in source report"}

def proof_obligation(proposition, source, status, dependencies=()):
    if status not in ("open","admitted","abandoned"):
        raise ValueError("only unresolved proof states accepted")
    if not proposition or not source:
        raise ValueError("exact proposition and source required")
    return {"proposition":proposition,"source":source,"state":status,
            "dependencies":list(dependencies),"certified":False}

def self_test():
    assert distribution(1) == (Fraction(1,3),Fraction(2,3))
    assert distribution(2) == tuple(Fraction(i,63) for i in (8,16,11,22,2,4))
    for n in range(1,7):
        assert sum(distribution(n)) == 1
    assert preceding_distribution(2) == distribution(1)
    assert isinstance(preceding_spectrum(1,1),NoPrecedingLevel)
    assert fourier(1,1).terms == ((Fraction(1,3),1),(Fraction(2,3),2))
    assert ratio(0,0).cause == "zero_over_zero"
    assert ratio(1,0).cause == "nonzero_over_zero"
    assert ratio(1,3) == Fraction(1,3)
    assert terminal_root_state({"LINES_GREEN":"0/7","CLOSED_MATH":False,
        "UNIVERSAL_GREEN":False})["state"] == "terminal_root_not_issued"
    assert not proof_obligation("P","example.lean:1","admitted")["certified"]
    print("MCNF explicit producer self-tests passed")

if __name__ == "__main__":
    self_test()

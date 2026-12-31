"""Quotient documented equivalences, keep producer directions acyclic separately."""
from dataclasses import dataclass
import re
@dataclass(frozen=True)
class Quotient:
    representative:dict
    edges:tuple
def quotient_certified_equivalences(nodes,equivalences,edges):
    p={i:i for i in nodes}
    def root(i):
        while p[i]!=i:i=p[i]
        return i
    for a,b,cert in equivalences:
        if not re.fullmatch(r"[0-9a-f]{40}",cert):raise ValueError("unverified equivalence")
        x,y=root(a),root(b);p[max(x,y)]=min(x,y)
    q={i:root(i) for i in p}
    reduced=tuple(sorted({(q[a],q[b]) for a,b in edges if q[a]!=q[b]}))
    seen=set();active=set()
    def visit(n):
        if n in active:raise ValueError("circular producer dependency")
        if n in seen:return
        active.add(n)
        for a,b in reduced:
            if a==n:visit(b)
        active.remove(n);seen.add(n)
    for n in q.values():visit(n)
    return Quotient(q,reduced)

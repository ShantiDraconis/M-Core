"""SGD: exact proof-path discovery on a certified directed graph.

A separating valuation refutes entailment *in this graph*, not the mathematical
proposition. No candidate or generated file is marked kernel-certified here.
"""
from dataclasses import dataclass
from collections import deque
from fractions import Fraction
import re

@dataclass(frozen=True)
class Node:
    id: int
    lean_type: str

@dataclass(frozen=True)
class Edge:
    source: int
    target: int
    term: str
    evidence_git_sha: str
    status: str

class ProofGraph:
    def __init__(self,nodes,edges):
        self.nodes={n.id:n for n in nodes}
        self.edges=tuple(edges)
        self.by_source={n:[] for n in self.nodes}
        for e in self.edges:
            if e.source not in self.nodes or e.target not in self.nodes:
                raise ValueError("untyped endpoint")
            if e.status!="CERTIFIED" or not re.fullmatch(r"[0-9a-f]{40}",e.evidence_git_sha):
                raise ValueError("unverified edge or unpinned evidence")
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*",e.term):
                raise ValueError("edge needs a named Lean proof term")
            self.by_source[e.source].append(e)
        # Explicit cyclic edges are not admitted as independent generation.
        visiting=set();done=set()
        def visit(u):
            if u in visiting:raise ValueError("cyclic dependency")
            if u in done:return
            visiting.add(u)
            for e in self.by_source[u]:visit(e.target)
            visiting.remove(u);done.add(u)
        for u in self.nodes:visit(u)
    def path(self,start,end):
        if start not in self.nodes or end not in self.nodes:raise ValueError("untyped query")
        q=deque([(start,[])])
        seen={start}
        while q:
            n,p=q.popleft()
            if n==end:return p
            for e in self.by_source[n]:
                if e.target not in seen:seen.add(e.target);q.append((e.target,p+[e]))
        return None
    def closure(self,starts):
        reachable=set(starts)
        if not reachable<=set(self.nodes):raise ValueError("untyped seed")
        q=deque(reachable)
        while q:
            for e in self.by_source[q.popleft()]:
                if e.target not in reachable:reachable.add(e.target);q.append(e.target)
        return reachable
    def separating_valuation(self,start,end):
        if end not in self.nodes:raise ValueError("untyped query")
        reached=self.closure([start])
        if end in reached:return None
        val={n:n in reached for n in self.nodes}
        assert val[start] and not val[end] and all(not val[e.source] or val[e.target] for e in self.edges)
        return val

def prioritize(impact,dependency,terminal,verification,cost,redundancy):
    if min(impact,dependency,terminal,verification,cost,redundancy)<0:
        raise ValueError("nonnegative priority inputs required")
    # Operational ranking only, not mathematical truth.
    return Fraction(25*impact+20*dependency+15*terminal+10*verification,1+cost+redundancy)

def emit_lean(graph,start,end,imports):
    path=graph.path(start,end)
    if path is None:raise ValueError("no certified edge chain")
    if not all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*",m) for m in imports):raise ValueError("bad import")
    term="h"
    for e in path:term=f"{e.term} ({term})"
    name=f"route_{start}_{end}"
    return "".join(f"import {m}\n" for m in imports)+f"""
namespace SGDGenerated
-- Generated only from named certified edges; replay still required.
theorem {name} (h : {graph.nodes[start].lean_type}) :
    {graph.nodes[end].lean_type} :=
  {term}
#print axioms {name}
end SGDGenerated
"""

def discover(graph, queries):
    results=[]
    for a,b in queries:
        p=graph.path(a,b)
        if p is not None:
            results.append({"source":a,"target":b,"status":"TRANSPORT_FOUND_REPLAY_REQUIRED","path":[e.__dict__ for e in p]})
        else:
            results.append({"source":a,"target":b,"status":"NOT_ENTAILED_BY_CURRENT_GRAPH","valuation":graph.separating_valuation(a,b),"scope":"finite propositional model of certified graph only, not refutation of mathematical target"})
    return results

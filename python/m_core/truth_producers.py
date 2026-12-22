"""MCNF evidence-preserving audit producers; observations are not proof certificates."""
from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Protocol, Iterable, Callable, Hashable
from collections import deque

class Path(Protocol):
    name: str
    samples: Callable[[int], tuple[float, float]]

class Adapter(Protocol):
    def base(self) -> float: ...
    def amplitude(self, A: float) -> float: ...
    def scale(self, lam: float) -> float: ...
    def dag_edges(self) -> Iterable[tuple[Hashable, Hashable]]: ...
    def zero_paths(self) -> Iterable[Path]: ...

@dataclass(frozen=True)
class NumericTruth:
    proposition: str
    origin: bool
    target: bool
    coefficient: Q
    order: int
    parameters: tuple[tuple[str, str], ...]
    scope: str

@dataclass(frozen=True)
class LogicalTruth:
    proposition: str
    value: bool
    evidence: tuple[str, ...]
    scope: str

@dataclass(frozen=True)
class Unresolved:
    proposition: str
    cause: str
    parameters: tuple[tuple[str, str], ...]

Outcome = NumericTruth | LogicalTruth | Unresolved

# No Boolean coercion is used for Unresolved. Coefficients are exact rational
# encodings of observed decimal representations, not exact PDE measurements.
def decimal(x: object) -> Q:
    return Q(str(x))

def params(**kw: object) -> tuple[tuple[str, str], ...]:
    return tuple((k, str(v)) for k,v in kw.items())

def compare(p: str, slack: Q, strict: bool, data: tuple[tuple[str,str], ...], scope: str) -> NumericTruth:
    b = slack > 0 if strict else slack >= 0
    return NumericTruth(p,b,b,slack,1,data,scope)

def signal(x: Outcome, t: Q) -> Q | Unresolved:
    match x:
        case NumericTruth():
            if t <= 0: return Unresolved(x.proposition,'outside_positive_time',params(t=t))
            return Q(int(x.target)) + x.coefficient*t**x.order
        case LogicalTruth():
            return Q(int(x.value)) if t > 0 else Unresolved(x.proposition,'outside_positive_time',params(t=t))
        case Unresolved():
            return x
    raise TypeError('input is outside Outcome')

def reach(edges: tuple[tuple[Hashable,Hashable], ...], src: Hashable, dst: Hashable) -> tuple[Hashable, ...]:
    queue=deque([(src,)])
    seen={src}
    while queue:
        p=queue.popleft()
        for a,b in edges:
            if a != p[-1]: continue
            if b == dst: return p+(b,)
            if b not in seen:
                seen.add(b); queue.append(p+(b,))
    return ()  # empty witness list, not a missing Boolean

def amplitude_bound(b: Q, delta: Q) -> NumericTruth | Unresolved:
    if b<=0 or not 0<delta<1:
        return Unresolved('A1 positive homogeneous witness','hypotheses_not_met',params(b=b,delta=delta))
    A=(1-delta)/b+1
    return compare('A*b > 1-delta', A*b-(1-delta),True,params(b=b,delta=delta,A=A,value=A*b),'exact conditional algebra: I(Au)=A I(u)')

def audit_A1_truth(I: Adapter, deltas: tuple[Q, ...]) -> tuple[Outcome, ...]:
    out=[]
    for d in deltas:
        try:
            b=decimal(I.base()); w=amplitude_bound(b,d)
            out.append(w)
            if isinstance(w,Unresolved): continue
            A=(1-d)/b+1; v=decimal(I.amplitude(float(A)))
            out.append(compare('observed I(Au)>1-delta',v-(1-d),True,params(b=b,delta=d,A=A,observed=v),'adapter sample, decimal encoding'))
        except (ValueError, TypeError, ArithmeticError) as e:
            out.append(Unresolved('A1 adapter sample',type(e).__name__,params(delta=d,detail=str(e))))
    return tuple(out) or (Unresolved('A1','no_delta_samples',()),)

def audit_A2_truth(I: Adapter) -> tuple[Outcome, ...]:
    edges=tuple(I.dag_edges())
    paths=tuple(reach(edges,a,b) for a,b in (('G1','G4'),('G4','G1'),('Y','a(t)'),('I','a(t)')))
    cycle=bool(paths[0] and paths[1]); downstream=not(cycle or paths[2] or paths[3])
    ev=tuple(str(p) for p in paths)+(str(edges),)
    return (LogicalTruth('G1/G4 feedback exists',cycle,ev,'declared finite graph'),LogicalTruth('downstream restriction holds',downstream,ev,'declared finite graph'))

def audit_A3_truth(I: Adapter, sizes: tuple[int, ...], tol: Q) -> tuple[Outcome, ...]:
    if not sizes or any(n<=0 for n in sizes) or tol<0:
        return (Unresolved('A3','invalid_sample_domain',params(sizes=sizes,tol=tol)),)
    out=[]; last=[]; paths=tuple(I.zero_paths()); valid=True
    for p in paths:
        ratios=[]
        for n in sizes:
            try:
                g0,h0=p.samples(n); g,h=decimal(g0),decimal(h0)
                data=params(path=p.name,n=n,g=g,h=h)
                if h==0:
                    valid=False; out.append(Unresolved('G/H','zero_over_zero' if g==0 else 'nonzero_over_zero',data)); continue
                r=g/h; ratios.append(r)
                out.append(compare('sample approach bound', Q(1,n)+tol-max(abs(g),abs(h)),False,data+(('ratio',str(r)),),'adapter sample, not a limit proof'))
            except (ValueError,TypeError,ArithmeticError) as e:
                valid=False; out.append(Unresolved('G/H',type(e).__name__,params(path=p.name,n=n,detail=str(e))))
        if len(ratios)==len(sizes): last.append(ratios[-1])
    if valid and len(last)>=2:
        out.append(compare('sample terminal ratios separated',max(last)-min(last)-tol,True,params(last=tuple(last),tol=tol),'finite observation, not path-limit theorem'))
    else: out.append(Unresolved('sample terminal ratios separated','insufficient_valid_paths',params(paths=len(paths),valid=len(last))))
    return tuple(out)

def audit_A4_truth(I: Adapter, scales: tuple[Q, ...], tol: Q) -> tuple[Outcome, ...]:
    out=[]
    for lam in scales:
        if lam<=0 or tol<0:
            out.append(Unresolved('A4 scale sample','outside_domain',params(lam=lam,tol=tol))); continue
        try:
            b=decimal(I.base()); v=decimal(I.scale(float(lam)))
            out.append(compare('observed scale error < tolerance',tol-abs(v-b),True,params(lam=lam,b=b,v=v,tol=tol),'finite adapter sample'))
        except (ValueError,TypeError,ArithmeticError) as e:
            out.append(Unresolved('A4 scale sample',type(e).__name__,params(lam=lam,detail=str(e))))
    out.append(Unresolved('epsilon_0 rigidity','scale_invariance_does_not_determine_threshold',params(candidate=Q(3,5))))
    out.append(Unresolved('tau rigidity','trajectory_and_rigidity_proof_required',params(formula='inf{T*-t:Q_j(t)>epsilon_0}')))
    return tuple(out)

def audit_truth(I: Adapter, deltas: tuple[Q, ...], sizes: tuple[int, ...], scales: tuple[Q, ...], path_tol: Q, scale_tol: Q) -> dict[str,tuple[Outcome, ...]]:
    return {'A1':audit_A1_truth(I,deltas),'A2':audit_A2_truth(I),'A3':audit_A3_truth(I,sizes,path_tol),'A4':audit_A4_truth(I,scales,scale_tol)}

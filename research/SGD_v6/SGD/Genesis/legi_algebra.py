#!/usr/bin/env python3
"""Exact basis-product genesis for the original ATK.LEGI.Evolution algebra."""
import itertools as it
import json
from fractions import Fraction
from pathlib import Path
import sympy as sp

NAMES = "alpha beta gamma delta epsilon eta theta kappa lam".split()
P = dict(zip(NAMES, sp.symbols(" ".join(NAMES))))
a,b,g,d,e,h,t,k,l = [P[n] for n in NAMES]
BASIS = tuple(range(4))
TABLE = {(0,j):(sp.S.One,j) for j in BASIS}
TABLE.update({(i,0):(sp.S.One,i) for i in BASIS})
TABLE.update({(1,1):(a,0),(2,2):(b,0),(3,3):(g,0),
              (1,2):(k,3),(2,1):(l,3),(1,3):(h,2),(3,1):(t,2),
              (2,3):(d,1),(3,2):(e,1)})
CONDITIONS = {
 "A1":a-h*k, "A2":a-l*t, "B1":b-e*k, "B2":b-d*l,
 "G1":g-d*h, "G2":g-e*t, "C1":k*t-h*l, "C2":d*k-e*l, "C3":d*t-e*h}
def associator(i,j,z):
    u,q=TABLE[i,j]; v,r=TABLE[q,z]
    x,w=TABLE[j,z]; y,r2=TABLE[i,w]
    out=[sp.S.Zero]*4
    out[r]+=u*v; out[r2]-=x*y
    return tuple(sp.expand(q) for q in out)
def product(x,y,params):
    out=[0]*4
    for i,j in it.product(BASIS,repeat=2):
        coefficient,r=TABLE[i,j]
        out[r] += x[i]*y[j]*coefficient.subs(params)
    return tuple(sp.expand(q) for q in out)
def vals(params):
    return {n: str(sp.factor(params.get(P[n],P[n]))) for n in NAMES}
def nonzero_triplets(params):
    return [{"triple":list(ijk),"residual":[str(q.subs(params)) for q in associator(*ijk)]}
       for ijk in it.product(range(1,4),repeat=3)
       if any(q.subs(params)!=0 for q in associator(*ijk))]
def check_known():
    # An exact source projection from Evolution.lean.
    assert product((0,2,8,18),(0,3,5,11),{})[0] == 6*a+40*b+198*g
    for ijk in it.product(BASIS,repeat=3):
        if 0 in ijk:
            assert associator(*ijk)==(0,0,0,0)
    all_triples=[]
    universal=sp.groebner(list(CONDITIONS.values()),*[P[n] for n in NAMES])
    distinct=set()
    for ijk in it.product(range(1,4),repeat=3):
        v=associator(*ijk)
        nz=[i for i,c in enumerate(v) if c!=0]
        assert len(nz)<=1
        assert all(universal.reduce(c)[1] == 0 for c in v)
        if nz: distinct.add(str(sp.Poly(v[nz[0]],*P.values()).monic().as_expr()))
        all_triples.append({"triple":list(ijk),"residual":[str(c) for c in v],
                            "nonzero_coordinate":nz[0] if nz else "identically_zero"})
    assert sum(t["nonzero_coordinate"]=="identically_zero" for t in all_triples)==3
    assert len(distinct)==15
    return all_triples
# Support completeness uses only the no-zero-divisors property of Q/R.
PAIRS=((k,l),(h,t),(d,e))
SIX=(k,l,h,t,d,e)
BINOMIALS=((k*h,l*t),(k*e,d*l),(d*h,e*t),(k*t,h*l),(d*k,e*l),(d*t,e*h))
def admissible_support(S):
    return all((q.free_symbols <= S)==(r.free_symbols <= S) for q,r in BINOMIALS)
def support_classification():
    all_supports=[]
    for bits in it.product((0,1),repeat=6):
        S={x for x,b in zip(SIX,bits) if b}
        if not admissible_support(S): continue
        complete=[q for q in PAIRS if set(q)<=S]
        assert len(S)<=1 or len(S)==2*len(complete)
        charts=[]
        for sign in ((-1,1) if len(complete)>=2 else (0,)):
            m={x:sp.S.Zero for x in SIX if x not in S}
            if sign:
                for u,v in complete: m[v]=sign*u
            m.update({a:(h*k).subs(m), b:(e*k).subs(m), g:(d*h).subs(m)})
            assert all(sp.expand(v.subs(m))==0 for v in CONDITIONS.values())
            charts.append({"common_ratio":sign if sign else "not_constrained",
                           "parameters":vals(m),"free_nonzero":[str(x) for x in SIX if x in S and x not in m]})
        all_supports.append({"support":[str(x) for x in SIX if x in S],"charts":charts})
    assert len(all_supports)==14
    assert sum(len(s["charts"]) for s in all_supports)==18
    return all_supports
def irredundant_countermodels():
    witnesses={}
    for row in it.product((-1,0,1),repeat=9):
        # exact integer arithmetic; parameter order matches original structure
        aa,bb,gg,dd,ee,hh,tt,kk,ll=row
        r=(aa-hh*kk,aa-ll*tt,bb-ee*kk,bb-dd*ll,gg-dd*hh,gg-ee*tt,
           kk*tt-hh*ll,dd*kk-ee*ll,dd*tt-ee*hh)
        bad=[i for i,q in enumerate(r) if q!=0]
        if len(bad)==1 and bad[0] not in witnesses:
            m=dict(zip(P.values(),map(sp.Integer,row)))
            name=list(CONDITIONS)[bad[0]]
            witnesses[bad[0]]={"omitted":name,"parameters":vals(m),
                               "residuals":dict(zip(CONDITIONS,map(str,r))),
                               "basis_witnesses":nonzero_triplets(m)}
            assert witnesses[bad[0]]["basis_witnesses"]
            if len(witnesses)==9: break
    assert len(witnesses)==9
    return [witnesses[i] for i in range(9)]
def main():
    triples=check_known()
    supports=support_classification()
    omit=irredundant_countermodels()
    # Fractions are converted to SymPy Rational without floating point.
    fr=[Fraction(2),Fraction(2),Fraction(2),Fraction(1),Fraction(2),
        Fraction(2),Fraction(1),Fraction(1),Fraction(2)]
    m=dict(zip(P.values(),[sp.Rational(q.numerator,q.denominator) for q in fr]))
    cr={n:str(q.subs(m)) for n,q in CONDITIONS.items()}
    assert list(cr.values())[:6]==["0"]*6
    assert all(v!="0" for v in list(cr.values())[6:])
    result={"source":"ATK.LEGI.Evolution.product; PR505 original",
            "name_order":NAMES,"basis_triples":triples,
            "counts":{"nonunit_triples":27,"unit_involving_triples":37,"identically_zero_nonunit":3,
                      "distinct_binomials_up_to_scalar":15,"irredundant_equations":9,
                      "support_patterns":14,"parametric_charts":18},
            "conditions":{n:str(q) for n,q in CONDITIONS.items()},
            "support_classification":supports,"omit_single_equation_countermodels":omit,
            "six_square_equations_countermodel":{"parameters":vals(m),"residuals":cr,
                                                   "basis_witnesses":nonzero_triplets(m)}}
    out=Path(__file__).with_name("evidence.json")
    out.write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
    print("PASS: 27 nonunit + 37 unit-involving triples; 15 binomials; 9 irredundant conditions; 14 supports; 18 charts")
if __name__=="__main__": main()


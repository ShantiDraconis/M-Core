#!/usr/bin/env python3
"""Integer interval certificate. No floating point or numerical zeta calls."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
import json,sys,hashlib
Q=10**30
def ceildiv(a,b): return -((-a)//b)
@dataclass(frozen=True)
class I:
    l:int
    u:int
    def __post_init__(self): assert self.l<=self.u
    @staticmethod
    def q(x):
        f=F(x); return I(f.numerator*Q//f.denominator,ceildiv(f.numerator*Q,f.denominator))
    @staticmethod
    def span(l,u): return I(I.q(l).l,I.q(u).u)
    def __add__(a,b):
        if not isinstance(b,I): b=I.q(b)
        return I(a.l+b.l,a.u+b.u)
    __radd__=__add__
    def __neg__(a): return I(-a.u,-a.l)
    def __sub__(a,b): return a+-b if isinstance(b,I) else a+I.q(-F(b))
    def __mul__(a,b):
        if not isinstance(b,I): b=I.q(b)
        p=[a.l*b.l,a.l*b.u,a.u*b.l,a.u*b.u]
        return I(min(p)//Q,ceildiv(max(p),Q))
    __rmul__=__mul__
    def recip(a):
        assert not a.l<=0<=a.u
        return I(Q*Q//a.u,ceildiv(Q*Q,a.l))
    def __truediv__(a,b):
        if not isinstance(b,I): b=I.q(b)
        return a*b.recip()
    def sq(a):
        lo=0 if a.l<=0<=a.u else min(a.l*a.l,a.u*a.u)
        hi=max(a.l*a.l,a.u*a.u)
        return I(lo//Q,ceildiv(hi,Q))
    def absup(a): return max(abs(a.l),abs(a.u))
    def lowerabs(a): return max(0,a.l,-a.u)
    def widen(a,e): return I(a.l-e,a.u+e)
@dataclass(frozen=True)
class C:
    r:I
    i:I
    @staticmethod
    def real(x): return C(I.q(x),I.q(0))
    def __add__(a,b):
        if not isinstance(b,C): b=C.real(b)
        return C(a.r+b.r,a.i+b.i)
    __radd__=__add__
    def __neg__(a): return C(-a.r,-a.i)
    def __sub__(a,b): return a+-b if isinstance(b,C) else a+C.real(-F(b))
    def __mul__(a,b):
        if not isinstance(b,C): b=C.real(b)
        return C(a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r)
    __rmul__=__mul__
    def recip(a):
        den=a.r.sq()+a.i.sq()
        return C(a.r/den,-a.i/den)
    def __truediv__(a,b): return a*(b if isinstance(b,C) else C.real(b)).recip()
    def sq(a): return C(a.r.sq()-a.i.sq(),(a.r*a.i)*2)
def atanh_log(y):
    u=(y-1)/(y+1); assert 0<=u<=F(1,3)
    m=32
    val=2*sum((u**(2*j+1)/F(2*j+1) for j in range(m)),F(0))
    tail=2*u**(2*m+1)/((2*m+1)*(1-u*u))
    return I.span(val,val+tail)
LOG2=atanh_log(F(2))
@lru_cache(None)
def logn(n):
    k=n.bit_length()-1; return LOG2*k+atanh_log(F(n,2**k))
def complex_exp(z):
    # Scale until L1 bound <=1; Taylor remainder exp(1)/21! <3/21!.
    m=0
    while z.r.absup()+z.i.absup()>Q:
        z=C(z.r/2,z.i/2); m+=1
    t=C.real(1); out=t
    for j in range(1,21):
        t=t*z*F(1,j); out=out+t
    err=I.q(F(3,factorial(21))).u
    out=C(out.r.widen(err),out.i.widen(err))
    for _ in range(m): out=out.sq()
    return out
@lru_cache(None)
def magnitude(n,sigma):
    return complex_exp(C(-logn(n)*sigma,I.q(0))).r
@lru_cache(None)
def phase(n,t):
    return complex_exp(C(I.q(0),-logn(n)*t))
def nminus(n,a,b,c,d):
    # Real magnitude monotone in sigma. Componentwise variation of unit
    # phase on t interval <= log(n)*(d-c)/2, by chord/arc inequality.
    mag=I(magnitude(n,b).l,magnitude(n,a).u)
    p=phase(n,(c+d)/2)
    err=(logn(n)*((d-c)/2)).u
    r=I(max(-Q,p.r.l-err),min(Q,p.r.u+err))
    i=I(max(-Q,p.i.l-err),min(Q,p.i.u+err))
    return C(mag*r,mag*i)
N=32
# sigma>=1/2, t<=15, sigma<=1. |s+j|<=16+j.
# B4(x)=x^2(1-x)^2 - 1/30, |B4|<=1/30.
# Remainder <= prod(16+j,j=0..3)/(720*(sigma+3)*N^(sigma+3));
# N^sigma>=4, sigma+3>=3. Use the same exact bound for all cells.
E=F(16*17*18*19,720*3*4*N**3)
EUP=I.q(E).u
def em(a,b,c,d):
    assert F(1,2)<=a<=b<=1 and 0<=c<=d<=15 and c>0
    s=C(I.span(a,b),I.span(c,d))
    su=C.real(0)
    for n in range(1,N): su+=nminus(n,a,b,c,d)
    p=nminus(N,a,b,c,d)
    # Euler-Maclaurin summation, m=2. The finite sum excludes N.
    su+=p*N/(s-1)+p*F(1,2)+p*s*F(1,12*N)-p*s*(s+1)*(s+2)*F(1,720*N**3)
    return I(su.r.l-EUP,su.r.u+EUP), I(su.i.l-EUP,su.i.u+EUP)
def cell(a,b,c,d,depth=0):
    r,i=em(a,b,c,d)
    # A coordinate margin is a lower bound for complex modulus.
    low=max(r.lowerabs(),i.lowerabs())
    if low>=Q//100:
        return [[str(a),str(b),str(c),str(d),r.l,r.u,i.l,i.u,low,depth]]
    if depth>=18: return [[str(a),str(b),str(c),str(d),r.l,r.u,i.l,i.u,0,depth]]
    if b-a>=d-c:
        m=(a+b)/2; return cell(a,m,c,d,depth+1)+cell(m,b,c,d,depth+1)
    m=(c+d)/2; return cell(a,b,c,m,depth+1)+cell(a,b,m,d,depth+1)
def verify_cover(a,b,c,d,rows):
    # Exact area, nonoverlap checked by the recursive tiling itself and
    # independent elementary partition verification via horizontal slices.
    rr=[([F(z) for z in x[:4]],x[8]) for x in rows]
    xs=sorted({a,b}|{v[0] for v,_ in rr}|{v[1] for v,_ in rr})
    for x,y in zip(xs,xs[1:]):
        ys=sorted((v[2],v[3]) for v,_ in rr if v[0]<=x and y<=v[1])
        assert ys and ys[0][0]==c and ys[-1][1]==d
        assert all(ys[j][1]==ys[j+1][0] for j in range(len(ys)-1))
    assert xs[0]==a and xs[-1]==b
def run(a,b,c,d,out):
    rows=cell(a,b,c,d)
    verify_cover(a,b,c,d,rows)
    # Recompute each enclosure, rather than relying on stored flags.
    for x in rows:
        r,i=em(*[F(z) for z in x[:4]])
        assert [r.l,r.u,i.l,i.u,max(r.lowerabs(),i.lowerabs())]==x[4:9]
    lo=min(x[8] for x in rows)
    doc={'domain':[str(x) for x in (a,b,c,d)],'normalization':'classical zeta(s), s=sigma+it','N':N,'error_bound':str(E),'integer_scale':Q,'rows':rows,'cells':len(rows),'min_coordinate_lower_bound':str(F(lo,Q)),'unresolved_cells':sum(x[8]==0 for x in rows),'max_depth':max(x[9] for x in rows),'proof_scope':'rigorous integer interval arithmetic using classical Euler-Maclaurin formula; not a Lean kernel proof'}
    json.dump(doc,open(out,'w'),indent=2)
    print({k:v for k,v in doc.items() if k!='rows'},flush=True)
if __name__=='__main__':
    vals=[F(x) for x in sys.argv[1:5]] if len(sys.argv)>4 else [F(5,8),F(7,8),F(14),F(57,4)]
    run(*vals,sys.argv[5] if len(sys.argv)>5 else 'compact1713/CERTIFICATE.json')

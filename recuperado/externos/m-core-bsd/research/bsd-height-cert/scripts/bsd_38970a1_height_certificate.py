from fractions import Fraction
import json, hashlib, math, sys

a1,a2,a3,a4,a6=1,-1,0,-285,1871
b2,b4,b6,b8=-3,-570,7484,-86838
c4,c6,Delta=13689,-1554957,85227390
BAD=[2,3,5,433]
POINTS={"P1":(Fraction(7),Fraction(10)),"P2":(Fraction(55,4),Fraction(107,8)),"P12":(Fraction(-19),Fraction(22))}
H_CENTER={"P1":0.6938989453894346,"P2":2.2432490276285665,"P12":3.3676045533448046}

def vp_int(n,p):
    n=abs(int(n))
    if n==0:return 10**9
    v=0
    while n%p==0:n//=p;v+=1
    return v
def vp(q,p):
    q=Fraction(q)
    if q==0:return 10**9
    return vp_int(q.numerator,p)-vp_int(q.denominator,p)
def local(P,p):
    x,y=P; N=vp(Delta,p)
    A=vp(3*x*x+2*a2*x+a4-a1*y,p)
    B=vp(2*y+a1*x+a3,p)
    C=vp(3*x**4+b2*x**3+3*b4*x*x+3*b6*x+b8,p)
    vc4=vp(c4,p)
    if A<=0 or B<=0: L=Fraction(max(0,-vp(x,p)),1); branch="A<=0_OR_B<=0"
    else:
        M=min(Fraction(B,1),Fraction(N,2))
        if vc4==0:L=M*(M-N)/N;branch="MULTIPLICATIVE"
        elif C>=3*B:L=Fraction(-2*B,3);branch="ADDITIVE_C_GE_3B"
        else:L=Fraction(-C,4);branch="ADDITIVE_OTHER"
    return dict(N=N,A=A,B=B,C=C,v_c4=vc4,L=L,branch=branch)

print("H1 — EXACT FINITE LOCAL HEIGHT COEFFICIENTS")
H1={}
for name,P in POINTS.items():
    H1[name]={}
    print("\n"+name)
    for p in BAD:
        r=local(P,p); H1[name][p]=r
        print(f"p={p} N={r['N']} A={r['A']} B={r['B']} C={r['C']} vc4={r['v_c4']} L={r['L']} [{r['branch']}]")

from flint import arb,ctx
ctx.prec=512
print("\nH1 — ARB ENCLOSURES")
finite={}
for name in POINTS:
    total=arb(0); pieces={}
    for p in BAD:
        L=H1[name][p]["L"]; term=(arb(L.numerator)/arb(L.denominator))*arb(p).log()
        pieces[str(p)]=str(term); total+=term
    finite[name]={"pieces":pieces,"sum":str(total)}
    print(name,"finite bad-prime sum =",total)

denom={}
print("\nDENOMINATOR c")
for name,(x,y) in POINTS.items():
    den=x.denominator; c=math.isqrt(den); ok=c*c==den
    assert ok
    denom[name]={"x_denominator":den,"c":c,"square_ok":ok}
    print(name,"den(x)=",den,"c=",c,"square=",ok)

def Dv(h1,h2,h12):
    J=(h12-h1-h2)/2
    return h1*h2-J*J
def minD(e):
    return min(Dv(H_CENTER["P1"]+s1*e,H_CENTER["P2"]+s2*e,H_CENTER["P12"]+s12*e)
               for s1 in (-1,1) for s2 in (-1,1) for s12 in (-1,1))
target=1e-6
assert minD(target)>0
serial={}
for n in H1:
    serial[n]={str(p):{**{k:v for k,v in r.items() if k!="L"},"L":str(r["L"])} for p,r in H1[n].items()}
artifact={"schema":"BSD-38970a1-H1-finite-local-v1","normalization":"Cremona canonical height normalization",
"curve":{"ainvs":[1,-1,0,-285,1871],"c4":c4,"c6":c6,"Delta":Delta,"bad_primes":BAD},
"H1_exact":serial,"finite_arb":finite,"denominator_c":denom,
"determinant":{"center":Dv(H_CENTER["P1"],H_CENTER["P2"],H_CENTER["P12"]),"target_common_radius":target,"min_D_at_target_box":minD(target)},
"status":{"H1_FORMULAS":"COMPUTED_EXACTLY","H2":"REQUIRES_CERTIFIED_ARCHIMEDEAN_TAIL","H3":"READY_AFTER_H2","INDEPENDENT":"NOT_YET","RANK_SUBGROUP":"NOT_CERTIFIED"}}
raw=json.dumps(artifact,indent=2,sort_keys=True)
fn="38970a1_H1_finite_local_v1.json"
open(fn,"w").write(raw)
print("\nRESULT")
print("ARTIFACT =",fn)
print("SHA256 =",hashlib.sha256(raw.encode()).hexdigest())
print("H1_FINITE_LOCAL = COMPUTED_EXACTLY")
print("H2_ARCHIMEDEAN = NEXT_BLOCKER")
print("H3 = READY_AFTER_H2")
print("INDEPENDENT = NOT_YET")
print("RANK_SUBGROUP = NOT_CERTIFIED")
print("new_gates = 0")
print("STEPS_REMAINING_ESTIMATE = 2")

"""Exact rational verification of the finite Gram cuts.
The logarithm interval uses the positive atanh series and a proved geometric
upper remainder. This does not prove the normalized periodic mean or RH.
"""
from fractions import Fraction as F
import json

def log_bounds(k, terms=12):
    z = F(1, 2*k+1)
    partial = 2*sum((z**(2*r+1)/ (2*r+1) for r in range(terms)), F(0))
    rem = 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return partial, partial+rem

def cell(i,j,k):
    A=F(1,i*j)
    B=F(k//i,j)+F(k//j,i)
    C=F((k//i)*(k//j),k*(k+1))
    lo,hi=log_bounds(k)
    assert B>=0 and lo<=hi
    return A-B*hi+C,A-B*lo+C

def exact(x):
    return {"numerator":str(x.numerator),"denominator":str(x.denominator),
            "domain":"rational","class":"exact_neutral_zero" if x==0 else "positive_finite" if x>0 else "negative_finite"}

def enclose(i,j,M):
    lo=hi=F(1,i*j)
    for k in range(1,M+1):
        a,b=cell(i,j,k)
        assert a<=b
        assert b>0
        # The original analytic cell is nonnegative, but do not replace its
        # interval lower bound by zero or erase the mixed term.
        lo+=a;hi+=b
    return lo,hi+F(1,M+1)

rows=[]
for i in range(1,5):
    for j in range(1,5):
        for M in (8,16,32):
            lo,hi=enclose(i,j,M)
            assert (lo,hi)==enclose(j,i,M)
            rows.append({"i":i,"j":j,"cut_cells":M,"lower":exact(lo),"upper":exact(hi),
                "tail":{"class":"strictly_positive_finite_at_every_finite_cut",
                        "upper":exact(F(1,M+1)),"limit":"exact_real_zero_from_positive",
                        "normalization":"not inferred from this finite enclosure"},
                "interval_width":exact(hi-lo)})
print(json.dumps({"method":"12-term rational atanh enclosure; exact whole-domain Gram cell series plus positive tail",
    "scope":"48 interval enclosures; no conjecture or asymptotic constant proved by the numerical test",
    "rows":rows},indent=2))

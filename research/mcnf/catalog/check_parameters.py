"""Finite checks for scoped MCNF examples; not proofs of open conjectures."""
import cmath
import json
import math
import sqlite3
import struct
from fractions import Fraction as F

def run():
    checks = {}
    n = 0
    for a in range(-6,7):
        for b in range(-6,7):
            for c,d in [(F(1),F(1)),(F(-2),F(3)),(F(3,7),F(-2,5))]:
                for t in [F(1,2),F(1,10),F(1,100)]:
                    assert (c*t**a)/(d*t**b) == c/d*t**(a-b)
                    n += 1
    checks['monomial_quotients'] = n
    for c in range(-100,101):
        for t in [F(1,2),F(1,10),F(1,100)]:
            assert (c*t)/t == c
    checks['zero_over_zero_paths'] = 603
    assert json.dumps({'root':None}) == '{"root": null}'
    with sqlite3.connect(':memory:') as db:
        assert db.execute('select 0.0/0.0, 1.0/0.0, -1.0/0.0').fetchone() == (None,None,None)
    checks['serialization_and_sql'] = 4
    assert float(F(1,2**1075)) == 0.0
    assert float(F(1,2**1074)) > 0
    assert struct.pack('>d',0.0).hex() == '0000000000000000'
    assert struct.pack('>d',-0.0).hex() == '8000000000000000'
    assert 2*(2**52-1) == 2**52+(2**52-2)
    checks['binary64'] = 5
    prev=()
    spectral=[]
    components=0
    for n in range(1,7):
        m=3**n; L=2*3**(n-1)
        if n==1:
            q=[F(1),F(0)]
        else:
            dl={pow(2,j,m//3):j for j in range(L//3)}
            q=[]
            for j in range(L):
                x=(pow(2,j,m)-1)//3
                q.append(prev[dl[x]] if j%2==0 and x%3 else F(0))
        p=[F(0)]*L
        p[0]=sum((q[a%L]*2**(L-a) for a in range(1,L+1)),F(0))/(2**L-1)
        for l in range(L-1,0,-1):
            p[l]=(q[(l+1)%L]+p[(l+1)%L])/2
        assert all(2*p[l]==q[(l+1)%L]+p[(l+1)%L] for l in range(L))
        assert sum(p)==1 and min(p)>=0
        if n==1: assert p==[F(1,3),F(2,3)]
        if n==2: assert p==[F(x,63) for x in (8,16,11,22,2,4)]
        components+=L
        M=max(abs(sum(float(x)*cmath.exp(-2j*math.pi*(k*pow(2,l,m)%m)/m) for l,x in enumerate(p))) for k in range(1,m) if k%3)
        spectral.append({'n':n,'components':L,'M_approx':M})
        prev=p
    checks['collatz_rational_components']=components
    assert abs(spectral[0]['M_approx']-1/math.sqrt(3))<1e-14
    return {'status':'finite checks passed','checks':checks,'spectral':spectral,'note':'Fourier magnitudes are floating-point approximations; recurrence components exact. No kernel certification.'}
if __name__=='__main__':
    print(json.dumps(run(),indent=2))

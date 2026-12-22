"""Replay rational finite approximation bounds; no Lean or deployment required."""
from fractions import Fraction as F
from math import lcm

def upper_bound(c,q,X):
    L=lcm(*range(1,len(c)+1))
    den=1000*q*L
    slope=sum(v*(L//i) for i,v in enumerate(c,1))
    scale=10**12
    total=0
    for a in range(q,q*X):
        r=den-sum(v*(a%(q*i))*(L//i) for i,v in enumerate(c,1))
        m=max(abs(r),abs(r-slope))
        num=m*m*q*scale
        d=den*den*a*(a+1)
        total+=(num+d-1)//d
    return F(slope,1000*L)**2+F(total,scale)+F((1000+sum(map(abs,c)))**2,1000**2*X)

cases=[
([-938,894,898,171,671,-410,575,81],32,10000,F(1340146238873,49000000000000),F(1,32)),
([-950,924,899,128,759,-527,629,-25,106,-414,439,-53,431,-339,-270,246],32,30000,F(1632367738049585419,81162081000000000000),F(1,49))]
if __name__=="__main__":
    for c,q,X,expected,target in cases:
        bound=upper_bound(c,q,X)
        assert bound==expected and bound<target
        print(len(c),bound,target,"FINITE_BOUND_PASS")
    print("LEAN_NOT_EXECUTED; ASYMPTOTIC_OPEN")

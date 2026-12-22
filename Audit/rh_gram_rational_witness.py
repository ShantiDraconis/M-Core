"""Exact rational upper bound for the original RH residual; not a Lean certificate."""
from fractions import Fraction as F
from math import lcm

c = [-938, 894, 898, 171, 671, -410, 575, 81]
N, q, X, scale = len(c), 32, 10000, 10**12
L = lcm(*range(1, N+1))
den = 1000*q*L
slope = sum(v*(L//i) for i,v in enumerate(c,1))
# x=1/t, dt=dx/x². On (0,1), chi=0 and rho_i=x/i.
head = F(slope,1000*L)**2
# On [a/q,(a+1)/q), no fractional-part discontinuity in interior.
# Residual is affine; max absolute value at endpoints (one-sided).
# Each interval mass is q/(a*(a+1)); round upper bounds upward.
total = 0
for a in range(q,q*X):
    r = den-sum(v*(a%(q*i))*(L//i) for i,v in enumerate(c,1))
    m = max(abs(r),abs(r-slope))
    num = m*m*q*scale
    d = den*den*a*(a+1)
    total += (num+d-1)//d
# |chi - sum c_i rho_i| <= 1 + sum |c_i|; integrate x^-2 on tail.
tail = F((1000+sum(map(abs,c)))**2,1000**2*X)
bound = head+F(total,scale)+tail
assert total == 24086249952
assert bound == F(1340146238873,49000000000000)
assert bound < F(1,32)
print("coefficients:", c, "/1000")
print("head:", head, "middle upper bound:", F(total,scale), "tail:", tail)
print("residual upper bound:", bound)
print("FINITE_TOLERANCE_WITNESS_1_32; LEAN_NOT_EXECUTED")

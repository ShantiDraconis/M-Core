"""Exact finite discovery of coprime-exponent modular obstructions.
A candidate excluded by a necessary condition cannot be a solution; satisfying
the filter is not a proof of a solution or a universal result.
"""
from math import gcd
from itertools import product
def exact_residual(a,b,c,x,y,z):
    return a**x+b**y-c**z
def prime_divisors(n):
    n=abs(n);p=2;out=[]
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0:n//=p
        p=3 if p==2 else p+2
    if n>1:out.append(n)
    return out
def valid(a,b,c,x,y,z):return min(a,b,c)>0 and min(x,y,z)>2 and gcd(a,b)==gcd(a,c)==gcd(b,c)==1
def channels(a,b,c,x,y,z,precision):
    # Each channel is (modulus, signed bases, respective exponents).
    mods=lambda n,e:[n**e] if precision else prime_divisors(n)
    if gcd(y,z)==1:
        for m in mods(a,x):yield m,b,c,y,z
    if gcd(x,z)==1:
        for m in mods(b,y):yield m,a,c,x,z
    if gcd(x,y)==1:
        for m in mods(c,z):
            if x%2:yield m,-a,b,x,y
            if y%2:yield m,a,-b,x,y
def common_root(m,b,c,y,z):
    if m<1 or gcd(b,m)!=1 or gcd(c,m)!=1 or gcd(y,z)!=1:return None
    if pow(b,y,m)!=pow(c,z,m):return None
    # Bezout: u*z+v*y=1, then t^z=b and t^y=c in the unit group.
    def eg(a,b):
        if b==0:return a,1,0
        g,x,y=eg(b,a%b);return g,y,x-(a//b)*y
    _,u,v=eg(z,y)
    t=(pow(b,u,m)*pow(c,v,m))%m
    assert pow(t,z,m)==b%m and pow(t,y,m)==c%m
    return t
def check(a,b,c,x,y,z,precision):
    if not valid(a,b,c,x,y,z):return False
    return all(common_root(m,b1,c1,y1,z1) is not None for m,b1,c1,y1,z1 in channels(a,b,c,x,y,z,precision))
def prime_filter(a,b,c,x,y,z):return check(a,b,c,x,y,z,False)
def precision_filter(a,b,c,x,y,z):return check(a,b,c,x,y,z,True)
def strict_search(ab_bound,c_bound,exponents):
    for a,b,c in product(range(2,ab_bound+1),range(2,ab_bound+1),range(2,c_bound+1)):
        t=(a,b,c,*exponents)
        if prime_filter(*t) and not precision_filter(*t):return t
    return None

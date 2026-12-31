"""Exact arithmetic test; only the normalized even-fourth (4,3,3) branch."""
from math import isqrt, gcd
bound = 10**6
pairs = solutions = 0
u = 1
while 432*u**4 < bound:
    P = 3888*u**8
    for f in range(1, isqrt(P)+1):
        if P % f:
            continue
        g = P//f
        if f >= g or gcd(f,g) != 1:
            continue
        pairs += 1
        s = isqrt(f+g)
        if s*s != f+g:
            continue
        b = g-f-216*u**4
        a, c = 6*u*s, b+432*u**4
        if b <= 0 or max(a,b,c) >= bound or gcd(a,b) != 1:
            continue
        assert a**4+b**3 == c**3
        solutions += 1
        print(a,b,c)
    u += 1
print(f"max_u={u-1}, coprime_factor_pairs={pairs}, primitive_solutions={solutions}")

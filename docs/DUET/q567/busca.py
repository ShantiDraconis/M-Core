# Busca numérica (refutação): soluções coprimas de a^x + b^y = c^z com a^x, b^y, c^z <= L,
# expoentes reduzidos (4 ou primo ímpar) e assinatura nas famílias Q5, Q6, Q7.
import sys, math
from collections import defaultdict
L = int(sys.argv[1]) if len(sys.argv) > 1 else 10**12
def isprime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5)+1):
        if n % d == 0: return False
    return True
exps = [e for e in range(3, 64) if e == 4 or (e % 2 == 1 and isprime(e))]
pw = defaultdict(list)          # valor -> [(base, expoente)]
for e in exps:
    b = 1
    while b**e <= L:
        pw[b**e].append((b, e)); b += 1
def fam(x, y, z):
    f = [x == 4, y == 4, z == 4]; n4 = sum(f)
    if n4 == 1:
        o = [v for v, t in zip((x, y, z), f) if not t]
        return 'Q5' if o[0] != o[1] else 'Q4'
    if n4 == 0:
        s = len({x, y, z})
        return {1: 'Q2', 2: 'Q6', 3: 'Q7'}[s]
    return 'Q1' if n4 == 3 else 'Q3'
vals = sorted(pw)
achados = []; pares = 0
for i, u in enumerate(vals):
    for v in vals[i:]:
        s = u + v
        if s > L: break
        pares += 1
        if s in pw:
            for (a, x) in pw[u]:
                for (b, y) in pw[v]:
                    if math.gcd(a, b) != 1: continue
                    for (c, z) in pw[s]:
                        if c < 2 or math.gcd(a, c) != 1 or math.gcd(b, c) != 1: continue
                        F = fam(x, y, z)
                        if F in ('Q5', 'Q6', 'Q7'):
                            achados.append((a, x, b, y, c, z, F))
print(f"L={L} expoentes={exps} potencias={len(vals)} pares={pares}")
print(f"solucoes_coprimas_Q5_Q7={len(achados)}")
for t in achados[:20]: print(t)

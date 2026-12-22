import json, sys, itertools, random
import mpmath as mp
sys.path.insert(0, sys.argv[3])
import xi_condensation as X
mp.mp.dps = int(sys.argv[2]); nmax = int(sys.argv[1])
a = [X.coeff(n) for n in range(nmax + 12)]
def det(M): return mp.det(mp.matrix(M))
res = {}
for k in (4, 5, 6):
    signs = []
    for n in range(nmax + 1):
        M = [[a[n + k - 1 + i - j] for j in range(k)] for i in range(k)]
        d = det(M)
        signs.append(int(mp.sign(d)))
    res[f"janela{k}_sinais"] = signs
    res[f"janela{k}_todas_pos"] = all(s > 0 for s in signs)
# amostra de menores gerais de ordem 4 com índices até 24
random.seed(7); neg = 0; tot = 0
for _ in range(3000):
    I = sorted(random.sample(range(24), 4)); J = sorted(random.sample(range(24), 4))
    M = [[(a[i - j] if j <= i else 0) for j in J] for i in I]
    d = det(M); tot += 1
    if d < -mp.mpf(10) ** (-(mp.mp.dps - 20)) * max(1, max(abs(x) for r in M for x in r)) ** 4: neg += 1
res["menores4_amostra"] = tot; res["menores4_negativos"] = neg
res["status"] = "OBSERVED (CONVERGING), not a kernel proof"; res["dps"] = mp.mp.dps; res["nmax"] = nmax
print(json.dumps(res))

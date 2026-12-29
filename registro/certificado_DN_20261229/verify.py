"""Cotas certificadas de D_N por forma quadrática (sem o alargamento do Cholesky intervalar).
Para qualquer c: Q(c) = 1 - 2 b·c + cᵀGc ≥ D_N  (cota superior: Q(c) avaliado em intervalos).
D_N = Q(c) - rᵀG⁻¹r, r = Gc - b  ⇒  D_N ≥ Q(c) - ‖r‖²·‖G_N⁻¹‖₂, e por entrelaçamento de Cauchy
‖G_N⁻¹‖₂ ≤ ‖G_M⁻¹‖₂ ≤ ‖X‖_F / (1 - ‖I - G_M X‖_F) para X ≈ G_M⁻¹ (M = N máximo)."""
import sys, json, time
from mpmath import mp, iv
import gram_bd as g
M = int(sys.argv[1]); P = int(sys.argv[2]); K = int(sys.argv[3]); dps = int(sys.argv[4]); out = sys.argv[5]
t0 = time.time()
import os, pickle
c = g.Cert(M, P, K, dps)
cache = f"G_{M}_{P}_{K}_{dps}.pkl"
if os.path.exists(cache):
    raw = pickle.load(open(cache, "rb"))
    lo = lambda t: t.strip('[]').split(',')[0].strip()
    hi = lambda t: t.strip('[]').split(',')[-1].strip()
    G = [[iv.mpf([lo(raw[i][j][0]), hi(raw[i][j][1])]) for j in range(M)] for i in range(M)]
else:
    G = [[c.G(i + 1, j + 1) for j in range(M)] for i in range(M)]
    pickle.dump([[(str(G[i][j].a), str(G[i][j].b)) for j in range(M)] for i in range(M)], open(cache, "wb"))
gam = iv.euler
b = [((c.log(k) if k > 1 else iv.mpf(0)) + 1 - gam) / k for k in range(1, M + 1)]
print("G pronto", time.time() - t0, file=sys.stderr, flush=True)
mp.dps = 2 * dps
mid = lambda x: (mp.mpf(x.a) + mp.mpf(x.b)) / 2
Gm = mp.matrix(M, M); bm = mp.matrix(M, 1)
for i in range(M):
    bm[i] = mid(b[i])
    for j in range(M): Gm[i, j] = mid(G[i][j])
L = mp.cholesky(Gm)
print("cholesky mp", time.time() - t0, file=sys.stderr, flush=True)
# y = L^{-1} b incremental
y = [mp.mpf(0)] * M
for i in range(M):
    s = bm[i]
    for k in range(i): s -= L[i, k] * y[k]
    y[i] = s / L[i, i]
# X = G^{-1} = L^{-T} L^{-1}
Linv = mp.inverse(L)
X = Linv.T * Linv
print("inversa mp", time.time() - t0, file=sys.stderr, flush=True)
Xi = [[iv.mpf(X[i, j]) for j in range(M)] for i in range(M)]
fro_E = iv.mpf(0)
for i in range(M):
    for j in range(M):
        s = iv.mpf(1 if i == j else 0)
        for k in range(M): s -= G[i][k] * Xi[k][j]
        u = max(abs(mp.mpf(s.a)), abs(mp.mpf(s.b)))
        fro_E += iv.mpf(u) ** 2
fro_E = iv.sqrt(fro_E)
fro_X = iv.sqrt(sum((iv.mpf(abs(X[i, j])) ** 2 for i in range(M) for j in range(M)), iv.mpf(0)))
assert fro_E.b < 1, fro_E
ninv = fro_X / (1 - fro_E)
print("norma inversa", mp.nstr(ninv.b, 8), "‖E‖_F", mp.nstr(fro_E.b, 5), time.time() - t0, file=sys.stderr, flush=True)
rows = []
Dlo = [None] * (M + 1); Dhi = [None] * (M + 1)
for N in range(1, M + 1):
    # c_N = L_N^{-T} y_N
    cn = [mp.mpf(0)] * N
    for i in reversed(range(N)):
        s = y[i]
        for k in range(i + 1, N): s -= L[k, i] * cn[k]
        cn[i] = s / L[i, i]
    ci = [iv.mpf(v) for v in cn]
    Q = iv.mpf(1); r2 = iv.mpf(0)
    for i in range(N):
        Gc = iv.mpf(0)
        for j in range(N): Gc += G[i][j] * ci[j]
        Q += ci[i] * (Gc - 2 * b[i])
        r2 += (Gc - b[i]) ** 2
    lo = Q - r2 * ninv
    Dlo[N] = lo.a; Dhi[N] = Q.b
    if N % 20 == 0: print(N, mp.nstr(Dlo[N], 25), mp.nstr(Dhi[N], 25), time.time() - t0, file=sys.stderr, flush=True)
s = lambda x: mp.nstr(x, 45)
for N in range(1, M + 1):
    r = {"N": N, "D_lo": s(Dlo[N]), "D_hi": s(Dhi[N])}
    if N < M:
        alo = 1 - Dhi[N + 1] / Dlo[N]; ahi = 1 - Dlo[N + 1] / Dhi[N]
        r["a_lo"] = s(alo); r["a_hi"] = s(ahi)
        if N >= 2:
            f = N * mp.log(N)
            r["NlogN_a_lo"] = s(alo * f); r["NlogN_a_hi"] = s(ahi * f)
    rows.append(r)
json.dump({"metodo": __doc__, "M": M, "P": P, "K": K, "dps": dps,
           "norma_inversa_sup": s(ninv.b), "frob_E_sup": s(fro_E.b), "linhas": rows}, open(out, "w"), indent=1)
print("ok", time.time() - t0)

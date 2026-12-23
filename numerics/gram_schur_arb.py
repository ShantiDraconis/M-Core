"""D_N de Báez-Duarte em L²(0,∞) por Gram/Schur, certificado em aritmética de bolas (Arb).

G_{hk} pela fórmula de Vasyunin (publicada): para mdc(h,k)=1,
  <ρ_h,ρ_k> = (log 2π − γ)(h+k)/(2hk) + (k−h)/(2hk)·log(h/k) − π/(2hk)·(V(h,k)+V(k,h)),
  V(h,k) = Σ_{m=1}^{k−1} {mh/k} cot(πm/k),
e <ρ_{dh},ρ_{dk}> = <ρ_h,ρ_k>/d (ATK.GramExato.escala). b_k = (1 − γ + log k)/k.
Confere com o kernel em N ≤ 2 (ATK.GramExato.DN_um, ATK.GramDois.DN_dois).
"""
import json, sys, math
from flint import arb, arb_mat, ctx
ctx.prec = int(sys.argv[2]) if len(sys.argv) > 2 else 256
Nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 40
g = arb.const_euler(); pi = arb.pi(); L = (2*pi).log() - g

def V(h, k):
    s = arb(0)
    for m in range(1, k):
        fr = arb((m*h) % k) / k
        s += fr * (pi*m/k).cot()
    return s

def G(h, k):
    d = math.gcd(h, k); h0, k0 = h//d, k//d
    val = L*(h0+k0)/(2*h0*k0) + arb(k0-h0)/(2*h0*k0)*(arb(h0)/k0).log() - pi/(2*h0*k0)*(V(h0,k0)+V(k0,h0))
    return val/d

def bvec(k): return (1 - g + arb(k).log())/k

M = arb_mat(Nmax, Nmax)
for i in range(Nmax):
    for j in range(i, Nmax):
        v = G(i+1, j+1); M[i, j] = v; M[j, i] = v
bb = arb_mat(Nmax, 1, [bvec(k+1) for k in range(Nmax)])
out = []
D_prev = None
for N in range(1, Nmax+1):
    A = arb_mat(N, N, [M[i, j] for i in range(N) for j in range(N)])
    b = arb_mat(N, 1, [bb[i, 0] for i in range(N)])
    x = A.solve(b)
    q = sum((b[i, 0]*x[i, 0] for i in range(N)), arb(0))
    D = 1 - q
    row = {"N": N, "D": [float(D.lower()), float(D.upper())], "D_mid": float(D.mid()), "raio": float(D.rad())}
    if D_prev is not None:
        alpha = 1 - D/D_prev
        row["alpha"] = float(alpha.mid()); row["alpha_raio"] = float(alpha.rad())
        n = N - 1
        row["alpha_vezes_nlogn"] = float((alpha*(n+2)*arb(n+2).log()).mid())
    row["D_vezes_logN"] = float((D*arb(N+1).log()).mid())
    out.append(row); D_prev = D
json.dump({"metodo": __doc__.strip(), "prec_bits": ctx.prec, "linhas": out}, open('/tmp/gram/gram_arb.json', 'w'), ensure_ascii=False, indent=1)
for r in out:
    print(r["N"], "%.10f" % r["D_mid"], "±%.1e" % r["raio"], r.get("alpha"), r.get("alpha_vezes_nlogn"), "%.4f" % r["D_vezes_logN"])

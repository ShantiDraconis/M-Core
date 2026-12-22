"""Produtores O1 / O1m (linha RH, Báez-Duarte): identidades, contraexemplos e margens para o kernel.

Uso:  python3 produtores_O1.py [dn_N1500_prec45.csv] [saida.json]

Q_N := D_N log(N + 2).  O1 (UniformLogBound) é  sup_N Q_N < ∞;  O1m é D_N → 0 (⟺ RH).

Partes:
  A. Identidades exatas (Decimal, 50 dígitos): D_1, D_2 (fórmulas do kernel, GramExato/GramDois) e
     D_3 em forma fechada (Vasyunin: G_13, G_23 com π/√3), contra o CSV de 45 dígitos.
  B. Certificado intervalar (frações exatas) de  D_3 ≤ 939/10^4  usando só as cotas que o kernel já
     prova para γ, π, log 2, log 3, log π (GamaCotas, Mathlib).  Rigoroso módulo a fórmula de Vasyunin
     para G_13 e G_23 (verificada por integração direta em verify_vasyunin.py).
  C. Buscas de contraexemplo sobre Q_N (N ≤ 1500): máximo, monotonia, cruzamento de C_0 = 2 + γ − log 4π,
     contração D_{2N} ≤ q D_N, decrescimento estrito de D_N.
  D. Margens racionais das desigualdades usadas em ATK/ProdutorO1*.lean.
"""
import csv, json, os, sys
from decimal import Decimal, getcontext
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nb_gram as nb

AQUI = os.path.dirname(os.path.abspath(__file__))
CSV = sys.argv[1] if len(sys.argv) > 1 else os.path.join(AQUI, "dn_N1500_prec45.csv")
OUT = sys.argv[2] if len(sys.argv) > 2 else os.path.join(AQUI, "produtores_O1.json")
falhas = []


def confere(nome, cond, detalhe=""):
    print(("OK   " if cond else "FALHA") + f" {nome} {detalhe}")
    if not cond:
        falhas.append(nome)
    return cond


# ---------------------------------------------------------------- A. identidades exatas
getcontext().prec = 50
K = nb.Constants()
g, gam, pi = K.log2pi - K.gamma, K.gamma, K.pi
L2, L3, r3 = Decimal(2).ln(), Decimal(3).ln(), Decimal(3).sqrt()


def solve_D(G, b):
    """D = 1 − bᵀ G⁻¹ b por eliminação de Gauss (tipo genérico: Decimal ou Fraction)."""
    n = len(b)
    A = [row[:] + [b[i]] for i, row in enumerate(G)]
    for i in range(n):
        for j in range(i + 1, n):
            f = A[j][i] / A[i][i]
            for k in range(i, n + 1):
                A[j][k] -= f * A[i][k]
    x = [0] * n
    for i in reversed(range(n)):
        x[i] = (A[i][n] - sum(A[i][k] * x[k] for k in range(i + 1, n))) / A[i][i]
    return 1 - sum(b[i] * x[i] for i in range(n)), x


def gram3(g, L2, L3, pi, r3, one=1):
    G11, G12 = g, 3 * g / 4 - L2 / 4
    G13 = 2 * g / 3 - L3 / 3 + pi / (18 * r3)
    G23 = 5 * g / 12 + (L2 - L3) / 12 - pi / (36 * r3)
    return [[G11, G12, G13], [G12, g / 2, G23], [G13, G23, g / 3]]


def bvec3(gam, L2, L3, one=1):
    return [one - gam, (L2 + one - gam) / 2, (L3 + one - gam) / 3]


rows = list(csv.DictReader(open(CSV)))
Dcsv = {int(r["N"]): Decimal(r["D_N"]) for r in rows}
D1 = 1 - (1 - gam) ** 2 / g
G2 = [[g, 3 * g / 4 - L2 / 4], [3 * g / 4 - L2 / 4, g / 2]]
D2, _ = solve_D(G2, bvec3(gam, L2, L3, Decimal(1))[:2])
D3, c3 = solve_D(gram3(g, L2, L3, pi, r3), bvec3(gam, L2, L3, Decimal(1)))
tol = Decimal(10) ** -40
res = {"A_identidades": {}}
for n, v in ((1, D1), (2, D2), (3, D3)):
    d = abs(v - Dcsv[n])
    confere(f"A{n}: forma fechada de D_{n} = CSV", d < tol, f"(|dif| = {d:.2E})")
    res["A_identidades"][f"D{n}"] = {"forma_fechada": str(v), "csv": str(Dcsv[n]), "dif": f"{d:.3E}"}
# G_13 e G_23 fechados contra o gram_entry do nb_gram (Vasyunin genérico)
cache = {}
G13n, G23n = nb.gram_entry(1, 3, K, cache), nb.gram_entry(2, 3, K, cache)
G3 = gram3(g, L2, L3, pi, r3)
confere("A4: G_13 = 2g/3 − log3/3 + π/(18√3)", abs(G3[0][2] - G13n) < tol)
confere("A5: G_23 = 5g/12 + (log2 − log3)/12 − π/(36√3)", abs(G3[1][2] - G23n) < tol)

# ---------------------------------------------------------------- B. certificado intervalar de D_3
class I:
    """Intervalo fechado [lo, hi] com extremos racionais exatos."""
    def __init__(s, lo, hi=None):
        s.lo, s.hi = F(lo), F(lo if hi is None else hi)
        assert s.lo <= s.hi
    @staticmethod
    def _c(x): return x if isinstance(x, I) else I(x)
    def __add__(s, o): o = I._c(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o): return s + (-I._c(o))
    def __rsub__(s, o): return I._c(o) - s
    def __mul__(s, o):
        o = I._c(o); p = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]
        return I(min(p), max(p))
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = I._c(o); assert o.lo > 0 or o.hi < 0
        return s * I(1 / o.hi, 1 / o.lo)
    def __rtruediv__(s, o): return I._c(o) / s
    def __pow__(s, n):
        r = I(1)
        for _ in range(n): r = r * s
        return r


# cotas que o kernel já certifica (nomes Lean entre parênteses)
iGam = I(F(5772156, 10**7), F(5772163, 10**7))          # ATK.GamaCotas.gama_cotas
iPi = I(F(3141592, 10**6), F(3141593, 10**6))           # Real.pi_gt_d6 / Real.pi_lt_d6
iL2 = I(F(6931471803, 10**10), F(6931471808, 10**10))   # Real.log_two_gt_d9 / log_two_lt_d9
iL3 = I(F(10986122884, 10**10), F(10986122890, 10**10)) # ATK.GamaCotas.log3_cotas
iLpi = I(F(11447295, 10**7), F(11447300, 10**7))        # ATK.GamaCotas.log_pi_cotas
r3lo, r3hi = F(17320508, 10**7), F(17320509, 10**7)
confere("B0: 1,7320508² < 3 < 1,7320509²", r3lo**2 < 3 < r3hi**2)
iR3 = I(r3lo, r3hi)
ig = iL2 + iLpi - iGam                                  # log 2π − γ
G3i = gram3(ig, iL2, iL3, iPi, iR3)
b3i = bvec3(iGam, iL2, iL3, I(1))
# c racional próximo do minimizador (a escolha não precisa ser rigorosa: D_3 ≤ Q(c) para todo c)
c = [F(round(float(x) * 10**8), 10**8) for x in c3]
Qc = I(1) - 2 * sum((b3i[i] * c[i] for i in range(3)), I(0)) \
     + sum((G3i[i][j] * (c[i] * c[j]) for i in range(3) for j in range(3)), I(0))
alvo = F(939, 10**4)
confere("B1: D_3 ≤ Q(c) < 939/10^4 (intervalar)", Qc.hi < alvo, f"(Q(c) ∈ [{float(Qc.lo):.10f}, {float(Qc.hi):.10f}])")
res["B_certificado_D3"] = {"c": [str(x) for x in c], "Qc_lo": str(float(Qc.lo)), "Qc_hi": str(float(Qc.hi)),
                           "alvo": "939/10^4", "folga": f"{float(alvo - Qc.hi):.3E}",
                           "rigor": "frações exatas; modulo a fórmula de Vasyunin para G_13 e G_23"}

# ---------------------------------------------------------------- C. contraexemplos sobre Q_N
C0 = 2 + gam - (4 * pi).ln()
Ns = sorted(Dcsv)
Q = {n: Dcsv[n] * Decimal(n + 2).ln() for n in Ns}
Q[0] = Decimal(2).ln()                                       # D_0 = 1
nmax = max(Q, key=lambda n: Q[n])
confere("C1: max_{N ≤ 1500} Q_N está em N = 1", nmax == 1, f"(Q_1 = {Q[1]:.15f})")
subidas = [n for n in Ns[:-1] if Q[n + 1] > Q[n]]
confere("C2: contraexemplo a 'Q_N decrescente' (há N com Q_{N+1} > Q_N)", len(subidas) > 0,
        f"({len(subidas)} subidas em 1..1499; primeira em N = {subidas[0] if subidas else None})")
abaixo = [n for n in Ns if Q[n] < C0]
nmin = min(Ns, key=lambda n: Q[n])
confere("C3: Q_N < C_0 para algum N ≤ 1500", len(abaixo) > 0,
        f"(primeiro N = {abaixo[0]}; mínimo Q_{nmin} = {Q[nmin]:.10f}; C_0 = {C0:.10f})")
estrita = all(Dcsv[n + 1] < Dcsv[n] for n in Ns[:-1])
confere("C4: D_{N+1} < D_N para todo N < 1500", estrita)
razoes = [(Dcsv[2 * n] / Dcsv[n], n) for n in Ns if 2 * n in Dcsv]
rmax = max(razoes)
confere("C5: max D_{2N}/D_N (N ≤ 750) perto de 1 (contração q < 1 falha)", rmax[0] > Decimal("0.9"),
        f"(max {rmax[0]:.6f} em N = {rmax[1]})")
QlogN = {n: Dcsv[n] * Decimal(n).ln() for n in Ns if n >= 2}
res["C_contraexemplos"] = {
    "Q1": str(Q[1]), "argmax_Q": nmax, "num_subidas": len(subidas), "primeiras_subidas": subidas[:12],
    "C0": str(C0), "primeiro_N_Q_menor_C0": abaixo[0] if abaixo else None, "N_min_Q": nmin, "Q_min": str(Q[nmin]),
    "Q_128": str(Q[128]), "Q_256": str(Q[256]), "Q_1500": str(Q[1500]),
    "DlogN_1500": str(QlogN[1500]), "D_decrescente_estrito": estrita,
    "max_D2N_sobre_DN": [str(rmax[0]), rmax[1]],
    "escada_texto": {str(n): str(Dcsv[n]) for n in (4, 8, 16, 32, 64, 128, 256)},
}

# ---------------------------------------------------------------- D. margens do kernel
l2hi, l3lo, l3hi = F(6931471808, 10**10), F(10986122884, 10**10), F(10986122890, 10**10)
Q1lo = F(85821, 10**5) * l3lo
m = {
    "Q1 > 94284/10^5": (Q1lo, F(94284, 10**5), Q1lo > F(94284, 10**5)),
    "log 2 < 94284/10^5 (N = 0)": (l2hi, F(94284, 10**5), l2hi < F(94284, 10**5)),
    "0,29·(3 log2 + log3 + 1/24) < 94284/10^5 (2 ≤ N ≤ 23)":
        (F(29, 100) * (3 * l2hi + l3hi + F(1, 24)), F(94284, 10**5), F(29, 100) * (3 * l2hi + l3hi + F(1, 24)) < F(94284, 10**5)),
    "0,0939·14 log2 < 94284/10^5 (3 ≤ N, N+2 ≤ 2^14)":
        (F(939, 10**4) * 14 * l2hi, F(94284, 10**5), F(939, 10**4) * 14 * l2hi < F(94284, 10**5)),
    "0,00823372·165 log2 < 94284/10^5 (256 ≤ N, N+2 ≤ 2^165)":
        (F(823372, 10**8) * 165 * l2hi, F(94284, 10**5), F(823372, 10**8) * 165 * l2hi < F(94284, 10**5)),
    "0,00823372·(8 log2 + 1/128) < 4619/10^5 (Q_256 < C_0)":
        (F(823372, 10**8) * (8 * l2hi + F(1, 128)), F(4619, 10**5), F(823372, 10**8) * (8 * l2hi + F(1, 128)) < F(4619, 10**5)),
}
res["D_margens"] = {}
for nome, (a, b, ok) in m.items():
    confere("D: " + nome, ok, f"({float(a):.8f} vs {float(b):.8f}, folga {float(b - a) if ok else float(a - b):.2E})")
    res["D_margens"][nome] = {"lado_esq": f"{float(a):.10f}", "lado_dir": f"{float(b):.10f}", "ok": ok}
confere("D: D_3 (CSV) ≤ 939/10^4 e D_256 (CSV) ≤ 823372/10^8",
        Dcsv[3] <= Decimal(939) / 10**4 and Dcsv[256] <= Decimal(823372) / 10**8)

res["falhas"] = falhas
json.dump(res, open(OUT, "w"), indent=1, ensure_ascii=False)
print(f"\n{'TUDO OK' if not falhas else 'FALHAS: ' + ', '.join(falhas)}  →  {OUT}")
sys.exit(1 if falhas else 0)

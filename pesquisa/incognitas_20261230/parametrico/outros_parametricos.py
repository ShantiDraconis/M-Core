"""NS, YM, BSD, PNP, Hodge, Beal com os números trocados por parâmetros.

Para cada problema: a estrutura (só operações), os parâmetros no lugar dos números, o que a estrutura força,
o que fica livre e onde o problema real cai na família.
"""
import json, sys, time, math, random
import numpy as np
import sympy as sp

sys.path.insert(0, "..")
from bsd_rank import an_list, CURVAS  # coeficientes a_n por contagem de pontos
from pnp_hodge_beal import dpll_nos

# ---------------- Navier–Stokes ----------------
def ns():
    a, c, e, g, d = sp.symbols('a c e gamma d', real=True)
    # ∂t u + α (u·∇)u = -ν (-Δ)^γ u - β ∇p ,  u_λ = λ^a u(λx, λ^c t), p_λ = λ^e p
    sol = sp.solve([sp.Eq(a + c, 2 * a + 1), sp.Eq(2 * a + 1, a + 2 * g), sp.Eq(e + 1, 2 * a + 1)], [a, c, e], dict=True)[0]
    k_energia = sp.simplify(2 * sol[a] - d)            # ||u_λ||_2^2 ~ λ^k
    gamma_c = sp.solve(sp.Eq(k_energia, 0), g)[0]      # energia crítica
    s_c = sp.simplify(sol[a] + 0 - d / 2 + 0)          # Ḣ^s: λ^{a + s - d/2} -> s_c = d/2 - a
    s_c = sp.simplify(d / 2 - sol[a])
    # coeficientes α, β, ν: escalas U, T, P (L livre) zeram todos?
    al, be, nu, L, U, T, P = sp.symbols('alpha beta nu L U T P', positive=True)
    eqs = [sp.Eq(al * U * T / L, 1), sp.Eq(nu * T / L ** (2 * g), 1), sp.Eq(be * P * T / (U * L), 1)]
    esc = sp.solve(eqs, [U, T, P], dict=True)[0]
    tabela = []
    for dd in (2, 3, 4):
        for gg in (sp.Rational(1), sp.Rational(5, 4), sp.Rational(3, 2)):
            k = k_energia.subs({g: gg, d: dd})
            tabela.append({"d": dd, "γ": str(gg), "expoente_energia": str(k),
                           "regime": "subcrítico" if k > 0 else ("crítico" if k == 0 else "supercrítico")})
    return {"estrutura": "∂t u + α (u·∇)u = -ν (-Δ)^γ u - β ∇p, ∇·u = 0, dimensão d",
            "parametros": ["α", "β", "ν", "γ (era 1)", "d (era 3)"],
            "escala": {str(k_): str(v) for k_, v in sol.items()},
            "α, β, ν": {"escalas_que_os_levam_a_1": {str(k_): str(v) for k_, v in esc.items()},
                        "leitura": "qualquer α, β, ν > 0 dá o mesmo problema: esses três números não carregam informação"},
            "expoente_energia(γ, d)": str(k_energia), "γ_critico(d)": str(gamma_c), "γ_critico(d=3)": str(gamma_c.subs(d, 3)),
            "d_critico(γ=1)": str(sp.solve(sp.Eq(k_energia.subs(g, 1), 0), d)[0]),
            "s_c(γ, d)": str(s_c), "tabela": tabela,
            "o_que_se_sabe": "γ ≥ (d+2)/4: regularidade global (Lions 1969); d = 2, γ = 1: resolvido (Ladyzhenskaya). Problema do milênio: d = 3, γ = 1 < 5/4 — a 1/4 do limiar"}

# ---------------- Yang–Mills ----------------
def ym():
    s = sp.symbols('s')
    nh = (-1) ** (2 * s) * ((2 * s) ** 2 - sp.Rational(1, 3))   # Nielsen–Hughes: contribuição por grau de spin
    glu = sp.nsimplify(nh.subs(s, 1))
    weyl = sp.nsimplify(nh.subs(s, sp.Rational(1, 2)))
    N, nf, d = sp.symbols('N n_f d', positive=True)
    b0 = glu * N + weyl * sp.Rational(1, 2) * 2 * nf           # T(fund) = 1/2, Dirac = 2 Weyl
    nf_max = sp.solve(sp.Eq(b0, 0), nf)[0]
    return {"estrutura": "μ dg/dμ = -(b0/16π²) g³ ; b0 = Σ_campos (-1)^{2s}((2s)² - 1/3)·T(R)",
            "parametros": ["spin s", "N", "n_f", "dimensão d"],
            "coef_glúon s=1 (era 11/3)": str(glu), "coef_Weyl s=1/2": str(weyl),
            "b0(N, n_f)": str(sp.expand(b0)), "liberdade_assintotica": f"n_f < {nf_max}", "SU(3)": f"n_f <= {math.floor(float(nf_max.subs(N, 3)) - 1e-9)}",
            "dimensao_de_g²": "4 - d", "regimes": {"d < 4": "super-renormalizável (2D resolvido exatamente)", "d = 4": "marginal: aqui está o problema",
                                                  "d > 4": "não renormalizável"},
            "gap": "Δ = κ·Λ, Λ = μ·exp(-8π²/(b0 g²)): κ é o único número que sobra e não sai de derivadas em g"}

# ---------------- BSD ----------------
def bsd():
    out = {}
    for nome in ("11a1", "37a1"):
        aa, N = CURVAS[nome]["a"], CURVAS[nome]["N"]
        an, _ = an_list(aa, N, 4000)
        an = np.array(an[1:], dtype=float); n = np.arange(1, len(an) + 1)
        Th = lambda t: float(np.sum(an * np.exp(-2 * np.pi * n * t)))
        # pontos longe do ponto fixo t = √K (se w = -1, Θ(√K) = 0 e a razão fica instável)
        ts = np.concatenate([np.linspace(1.3, 2.6, 10), 1 / np.linspace(1.3, 2.6, 10)])
        def resid(x):
            lK, W, E = x
            K = math.exp(lK)
            tt = ts * math.sqrt(K)
            return np.array([(Th(K / t) - E * t ** W * Th(t)) / (abs(Th(t)) + abs(Th(K / t))) for t in tt])
        melhor = None
        for lK in np.linspace(math.log(1 / 200), math.log(1.0), 1500):
            K = math.exp(lK)
            tt = ts * math.sqrt(K)
            r = np.array([Th(K / t) / Th(t) for t in tt])
            if np.any(r == 0) or not (np.all(r > 0) or np.all(r < 0)): continue
            M = np.stack([np.log(tt), np.ones_like(tt)], 1)
            sol, *_ = np.linalg.lstsq(M, np.log(np.abs(r)), rcond=None)
            err = float(np.linalg.norm(M @ sol - np.log(np.abs(r))))
            if melhor is None or err < melhor[0]:
                melhor = (err, lK, float(sol[0]), float(np.sign(r[0]) * math.exp(sol[1])))
        from scipy.optimize import least_squares
        r = least_squares(resid, np.array(melhor[1:]), method="lm", xtol=1e-15, ftol=1e-15)
        lK, W, E = r.x
        K = math.exp(lK); err = float(np.linalg.norm(r.fun))
        out[nome] = {"K (era 1/N)": K, "1/K": 1 / K, "N": N, "W (era 2)": W, "E (era w·N)": E, "w = E·K": E * K,
                     "centro_s = W/2": W / 2, "residuo": err}
    out["estrutura"] = "Θ(K/t) = E · t^W · Θ(t), Θ(t) = Σ a_n e^{-2π n t}  (equivalente à equação funcional de L(E,s))"
    out["leitura"] = "a estrutura devolve K = 1/N, W = 2, logo o ponto de BSD é s = W/2 = 1; o posto (ordem do zero ali) continua sendo a incógnita aberta"
    return out

# ---------------- P vs NP ----------------
def pnp(seed=5):
    rnd = random.Random(seed)
    def inst(n, k, alpha):
        cls = []
        for _ in range(round(alpha * n)):
            vs = rnd.sample(range(1, n + 1), k)
            cls.append([v if rnd.random() < 0.5 else -v for v in vs])
        return cls
    curva = {}
    for k, alphas in ((2, np.arange(0.2, 3.01, 0.2)), (3, np.arange(3.0, 5.61, 0.2))):
        pts = []
        for al in alphas:
            sats = [dpll_nos(inst(60, k, al), 60)[1] for _ in range(60)]
            pts.append((round(float(al), 2), sum(sats) / len(sats)))
        P = np.array([p for _, p in pts]); A = np.array([a_ for a_, _ in pts])
        dP = -np.gradient(P, A)
        curva[k] = {"P_sat(α), n=60": pts, "α_c (máximo de -dP/dα)": float(A[np.argmax(dP)])}
    exps = {}
    for k, al in ((2, 1.0), (3, 4.26)):
        tab = []
        for n in (20, 40, 60, 80, 100, 120):
            nos = [max(dpll_nos(inst(n, k, al), n)[0], 1) for _ in range(25)]
            tab.append((n, float(np.median(nos))))
        x = np.array([t_[0] for t_ in tab], dtype=float); y = np.log2([t_[1] for t_ in tab])
        def ajuste(X):
            cf = np.polyfit(X, y, 1); pred = np.polyval(cf, X)
            return float(cf[0]), float(1 - np.sum((y - pred) ** 2) / np.sum((y - y.mean()) ** 2))
        c_exp, r2_exp = ajuste(x)
        c_pol, r2_pol = ajuste(np.log2(x))
        exps[k] = {"tabela(n, mediana_nos)": tab, "exponencial: c em 2^{c n}": c_exp, "R2_exponencial": r2_exp,
                   "polinomial: grau em n^g": c_pol, "R2_polinomial": r2_pol}
    return {"estrutura": "k-SAT com densidade α = cláusulas/variáveis", "parametros": ["k (era 3)", "α (era 4.26)"],
            "transicao": curva, "expoentes": exps,
            "literatura": {"α_c(2)": 1, "α_c(3)": "≈ 4.267 (n → ∞)", "2-SAT": "em P (tempo linear)", "k ≥ 3": "NP-completo"},
            "leitura": "o '3' é o primeiro valor de k onde o problema vira NP-completo; P vs NP pergunta se k = 3 tem algoritmo polinomial — a fronteira k = 2 | k = 3 não é um número a ajustar"}

# ---------------- Hodge ----------------
def hodge():
    t, dd = sp.symbols('t d')
    def hpq(n, d):
        F = sp.Poly(sp.cancel(((1 - t ** (d - 1)) / (1 - t)) ** (n + 2)), t)
        return [int(F.coeff_monomial(t ** ((q + 1) * d - (n + 2)))) if (q + 1) * d - (n + 2) >= 0 else 0 for q in range(n + 1)]
    # superfícies em P^3 e 3-folds em P^4: h^{p,q} como polinômios no grau d (interpolação exata)
    sup = [(d, hpq(2, d)) for d in range(1, 9)]
    h20 = sp.factor(sp.interpolate([(d, v[0]) for d, v in sup], dd))
    h11 = sp.factor(sp.interpolate([(d, v[1] + 1) for d, v in sup], dd))
    tres = [(d, hpq(3, d)) for d in range(1, 10)]
    h30 = sp.factor(sp.interpolate([(d, v[0]) for d, v in tres], dd))
    h21 = sp.factor(sp.interpolate([(d, v[1]) for d, v in tres], dd))
    conhecido = []
    for n in range(1, 7):
        for p in range(0, n + 1):
            status = "sim (trivial)" if p in (0, n) else ("sim (Lefschetz (1,1))" if p == 1 else
                     "sim (Lefschetz difícil)" if p == n - 1 else "aberto em geral")
            conhecido.append({"n": n, "p": p, "status": status})
    abertos = [(c["n"], c["p"]) for c in conhecido if c["status"] == "aberto em geral"]
    return {"estrutura": "classes racionais em H^{2p} ∩ H^{p,p} são combinações de ciclos algébricos de codim p",
            "parametros": ["grau d", "dimensão n", "codimensão p", "coeficientes (ℚ)"],
            "superficie_em_P3": {"h^{2,0}(d)": str(h20), "h^{1,1}(d)": str(h11)},
            "3fold_em_P4": {"h^{3,0}(d)": str(h30), "h^{2,1}(d)": str(h21)},
            "diagonal_p=q": "simetria h^{p,q} = h^{q,p}: o grau 2p tem centro q = 2p/2 = p — os ciclos caem no centro",
            "coeficientes": {"ℤ": "falso (Atiyah–Hirzebruch 1962)", "ℚ": "a conjectura"},
            "primeiro_aberto": "n = 4, p = 2", "pares_abertos_n<=6": abertos}

# ---------------- Beal ----------------
def beal(limite=10 ** 7):
    pots = {}
    for b in range(2, int(limite ** 0.5) + 2):
        v, e = b * b, 2
        while v <= limite:
            pots.setdefault(v, []).append((b, e)); v *= b; e += 1
    lista = sorted(pots.items())
    valores = set(pots)
    achados = []
    for i, (va, la) in enumerate(lista):
        for vb, lb in lista[i:]:
            s = va + vb
            if s > limite: break
            if s in valores:
                for (A, x) in la:
                    for (B, y) in lb:
                        for (C, z) in pots[s]:
                            if math.gcd(math.gcd(A, B), C) != 1: continue
                            chi = sp.Rational(1, x) + sp.Rational(1, y) + sp.Rational(1, z) - 1
                            if chi < 0:
                                achados.append({"eq": f"{A}^{x} + {B}^{y} = {C}^{z}", "χ": str(chi), "min_expoente": min(x, y, z)})
    por_m = {m: sum(1 for a_ in achados if a_["min_expoente"] >= m) for m in (2, 3)}
    return {"estrutura": "A^x + B^y = C^z, mdc(A,B,C) = 1, expoentes ≥ m", "parametros": ["m (era 3)", "χ = 1/x+1/y+1/z-1"],
            "caixa": f"A^x, B^y, C^z ≤ {limite}", "solucoes_hiperbolicas_coprimas": achados, "contagem_por_m": por_m,
            "leitura": "com m = 2 já aparecem soluções coprimas (χ < 0); com m = 3 nenhuma na caixa: o '3' de Beal é o primeiro limiar sem solução conhecida"}

def main(out):
    t0 = time.time()
    res = {}
    for nome, f in (("NS", ns), ("YM", ym), ("BSD", bsd), ("PNP", pnp), ("Hodge", hodge), ("Beal", beal)):
        t1 = time.time()
        res[nome] = f()
        print(nome, round(time.time() - t1, 1), "s", flush=True)
    res["segundos"] = round(time.time() - t0, 1)
    json.dump(res, open(out, "w"), ensure_ascii=False, indent=1, default=str)

if __name__ == "__main__":
    main(sys.argv[1])

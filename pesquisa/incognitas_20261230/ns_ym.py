"""Navier–Stokes e Yang–Mills: parâmetros como incógnitas.

NS-1 (derivar a equação): u_λ(x,t) = λ^a u(λ^b x, λ^c t), p_λ = λ^e p(...). Incógnitas a, c, e (b = 1).
     Exigir que cada termo escale igual determina a, c, e; daí os expoentes críticos s_c (Sobolev) e q_c (Lebesgue)
     e a reta de Prodi–Serrin 2/p + 3/q = 1.
NS-2 (problema inverso): viscosidade ν desconhecida, recuperada de "medidas" de energia de Taylor–Green
     por derivada (ν = -(1/4) d log E/dt) e pela identidade de energia (dE/dt = -ν Z, Z = ∫ω²).
YM-1 (integrar a equação do grupo de renormalização): μ dg/dμ = -b0 g^3 - b1 g^5  ->  Λ.
     O gap Δ = κ Λ; todas as derivadas de Λ(g) = μ exp(-1/(2 b0 g^2)) em g = 0 são nulas.
YM-2 (rede 2D SU(2), solúvel): tensão de corda σ desconhecida, recuperada da derivada de -log W(A) em A
     por Monte Carlo e comparada com o valor exato -log(I_2(β)/I_1(β)).
"""
import json, sys, time, math
import numpy as np
import sympy as sp
from scipy.special import iv

def ns_escala():
    a, c, e, lam = sp.symbols('a c e lambda', real=True)
    b = 1
    termos = {"∂t u": a + c, "(u·∇)u": 2 * a + b, "ν Δu": a + 2 * b, "∇p": e + b}
    sol = sp.solve([sp.Eq(termos["∂t u"], termos["(u·∇)u"]), sp.Eq(termos["(u·∇)u"], termos["ν Δu"]),
                    sp.Eq(termos["∇p"], termos["ν Δu"])], [a, c, e], dict=True)[0]
    d = 3
    s, q = sp.symbols('s q', real=True)
    # ||u_λ(·,0)||_{Ḣ^s} = λ^{a + s - d/2} ||u||  ;  ||u_λ||_{L^q} = λ^{a - d/q} ||u||
    s_c = sp.solve(sp.Eq(sol[a] + s - sp.Rational(d, 2), 0), s)[0]
    q_c = sp.solve(sp.Eq(sol[a] - sp.Rational(d) / q, 0), q)[0]
    energia = sol[a] * 2 - d  # ||u_λ||_2^2 ~ λ^{2a - d}
    P, Q = sp.symbols('p q_', positive=True)
    # ||u_λ||_{L^p_t L^q_x} = λ^{a - d/q - 2/p}  -> invariância: 2/p + d/q = 1
    serrin = sp.Eq(2 / P + sp.Integer(d) / Q, sol[a])
    leray = {"ansatz": "u = (T - t)^(-α) U(x / (T - t)^β)", "β": "1/2", "α": str(sp.Rational(sol[a], sol[c]))}
    return {"a": str(sol[a]), "c": str(sol[c]), "e(pressão)": str(sol[e]),
            "s_c (Ḣ^s crítico)": str(s_c), "q_c (L^q crítico)": str(q_c),
            "expoente da energia ||u_λ||_2^2 ~ λ^k, k": str(energia),
            "leitura_energia": "k = -1 < 0: a energia é supercrítica (não controla escalas pequenas) — o coração do problema",
            "Prodi–Serrin": str(serrin), "Leray auto-similar": leray}

def ns_inverso(nu_true=0.0137, n=64):
    x = np.linspace(0, 2 * np.pi, n, endpoint=False)
    X, Y = np.meshgrid(x, x, indexing='ij')
    ts = np.linspace(0, 20, 41)
    E, Z = [], []
    k = np.fft.fftfreq(n, 1 / n)
    KX, KY = np.meshgrid(k, k, indexing='ij')
    for t in ts:
        f = math.exp(-2 * nu_true * t)
        u = np.sin(X) * np.cos(Y) * f
        v = -np.cos(X) * np.sin(Y) * f
        E.append(0.5 * np.mean(u * u + v * v) * (2 * np.pi) ** 2)
        uh, vh = np.fft.fft2(u), np.fft.fft2(v)
        om = np.real(np.fft.ifft2(1j * KX * vh - 1j * KY * uh))
        Z.append(np.mean(om * om) * (2 * np.pi) ** 2)
    E, Z = np.array(E), np.array(Z)
    dlogE = np.gradient(np.log(E), ts)
    dE = np.gradient(E, ts)
    nu_1 = float(np.median(-dlogE / 4))
    nu_2 = float(np.median(-dE / Z))  # dE/dt = -ν ∫|∇u|² = -ν ∫ω² (2D periódico)
    return {"nu_verdadeiro(oculto)": nu_true, "nu_por_derivada_de_log_E": nu_1, "nu_pela_identidade_de_energia": nu_2,
            "erro_rel_1": abs(nu_1 - nu_true) / nu_true, "erro_rel_2": abs(nu_2 - nu_true) / nu_true}

def ym_rg():
    g, N, mu = sp.symbols('g N mu', positive=True)
    b0 = sp.Rational(11, 3) * N / (16 * sp.pi ** 2)
    b1 = sp.Rational(34, 3) * N ** 2 / (16 * sp.pi ** 2) ** 2
    # integra μ dg/dμ = -b0 g^3 (1 laço): 1/g^2(μ) = 2 b0 log(μ/Λ)  ->  Λ = μ exp(-1/(2 b0 g^2))
    Lam1 = mu * sp.exp(-1 / (2 * b0 * g ** 2))
    # 2 laços: Λ = μ exp(-1/(2 b0 g^2)) (b0 g^2)^(-b1/(2 b0^2)) (1 + O(g^2))
    Lam2 = Lam1 * (b0 * g ** 2) ** (-b1 / (2 * b0 ** 2))
    dRG = sp.simplify(mu * sp.diff(Lam1, mu) + (-b0 * g ** 3) * sp.diff(Lam1, g))
    expo = sp.simplify(-b1 / (2 * b0 ** 2))
    t = sp.symbols('t', positive=True)
    f = sp.exp(-1 / t ** 2)
    derivs = [sp.limit(sp.diff(f, t, k), t, 0, '+') for k in range(0, 7)]
    return {"b0": str(b0), "b1": str(b1), "b0(SU3)": str(b0.subs(N, 3)), "b0·16π²(SU3)": "11",
            "Λ (1 laço)": str(Lam1), "expoente 2 laços de (b0 g²)": str(expo), "expoente(SU3)": str(expo.subs(N, 3)),
            "invariância RG de Λ (deve ser 0)": str(dRG),
            "derivadas de exp(-1/g²) em g=0, ordens 0..6": [str(x) for x in derivs],
            "leitura": "Δ = κ Λ: toda a série de Taylor em g é zero, então nenhuma ordem de derivação perturbativa vê o gap; κ não sai de cálculo analítico (só da rede, numericamente)"}

def ym_rede2d(beta=2.0, amostras=400000, seed=7):
    rng = np.random.default_rng(seed)
    def amostra_a0(m):
        out = []
        while len(out) < m:
            a0 = rng.uniform(-1, 1, 4 * m)
            acc = rng.uniform(0, 1, 4 * m) < np.sqrt(1 - a0 ** 2) * np.exp(beta * (a0 - 1))
            out.extend(a0[acc].tolist())
        return np.array(out[:m])
    def su2(m):
        a0 = amostra_a0(m)
        v = rng.normal(size=(m, 3)); v /= np.linalg.norm(v, axis=1)[:, None]
        r = np.sqrt(1 - a0 ** 2)
        return np.concatenate([a0[:, None], r[:, None] * v], axis=1)  # quatérnio unitário
    def qmul(p, q):
        a1, b1, c1, d1 = p.T; a2, b2, c2, d2 = q.T
        return np.stack([a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2, a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
                         a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2, a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2], axis=1)
    areas = list(range(1, 6))
    W = []
    for A in areas:
        U = su2(amostras)
        for _ in range(A - 1):
            U = qmul(U, su2(amostras))
        W.append(float(np.mean(U[:, 0])))
    W = np.array(W)
    sl = np.polyfit(areas[:4], -np.log(W[:4]), 1)[0]
    exato = -math.log(iv(2, beta) / iv(1, beta))
    return {"beta": beta, "W(A) Monte Carlo": [round(x, 5) for x in W], "sigma_por_derivada": float(sl),
            "sigma_exato": exato, "erro_rel": abs(sl - exato) / exato,
            "leitura": "em 2D a tensão sai exata; em 4D contínuo é justamente o que falta construir"}

def main(out):
    t0 = time.time()
    res = {"NS_escala": ns_escala(), "NS_inverso_viscosidade": ns_inverso(), "YM_grupo_de_renormalizacao": ym_rg(),
           "YM_rede_2D_SU2": ym_rede2d()}
    res["segundos"] = round(time.time() - t0, 1)
    json.dump(res, open(out, "w"), ensure_ascii=False, indent=1)
    print(json.dumps(res, ensure_ascii=False, indent=1))

if __name__ == "__main__":
    main(sys.argv[1])

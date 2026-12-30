"""RH com todos os números trocados por parâmetros.

Estrutura conhecida (só operações): Λ(s) = A^(-s) · Γ(B s + C) · F(s)   e   Λ(s) = E · Λ(D - s).
Incógnitas: A, B, C, D, E (no lugar de √π, 1/2, 0, 1, 1). Linha dos zeros: Re ρ = θ (no lugar de 1/2).
Derivar: mínimos quadrados com jacobiano por diferenças (Gauss–Newton/LM) a partir de chutes aleatórios.

F = ζ: a estrutura devolve os números?  F = Davenport–Heilbronn: mesma estrutura, mas sem produto de Euler.
"""
import json, sys, time
import numpy as np
import mpmath as mp
from scipy.optimize import least_squares

mp.mp.dps = 15
PONTOS = [complex(sig, t) for sig in (0.25, 0.7) for t in (0.9, 3.1, 5.3)]

def residuos(F, x):
    lA, B, C, D, lE = x
    A, E = mp.e ** lA, mp.e ** lE
    out = []
    for s in PONTOS:
        s = mp.mpc(s)
        try:
            L1 = A ** (-s) * mp.gamma(B * s + C) * F(s)
            L2 = E * A ** (-(D - s)) * mp.gamma(B * (D - s) + C) * F(D - s)
            r = L1 / L2 - 1
            out += [float(r.real), float(r.imag)]
        except (ValueError, ZeroDivisionError):
            out += [1e3, 1e3]
    return np.array(out)

def recuperar(F, passo=0.05):
    """Grade em (B, C, D); para cada ponto, log A e log E saem por mínimos quadrados lineares na forma logarítmica:
    log Λ(s) - log Λ(D-s) - log E = -(2s - D) log A + [logΓ(Bs+C) - logΓ(B(D-s)+C)] + [log F(s) - log F(D-s)]
    Depois Levenberg–Marquardt (jacobiano por derivadas numéricas) nos 5 parâmetros juntos."""
    from scipy.special import loggamma
    S = np.array(PONTOS)
    logF_s = np.array([complex(mp.log(F(mp.mpc(z)))) for z in S])
    Bs = np.arange(0.1, 2.0001, passo); Cs = np.arange(-1.0, 1.5001, passo); Ds = np.arange(0.5, 1.5001, passo)
    melhores = []
    for D in Ds:
        logF_r = np.array([complex(mp.log(F(mp.mpc(D - z)))) for z in S])
        base = logF_s - logF_r
        for B in Bs:
            for C in Cs:
                g = loggamma(B * S + C) - loggamma(B * (D - S) + C)
                if not np.all(np.isfinite(g)): continue
                y = g + base                      # = (2s-D) lA + lE  (mod 2πi)
                y = y.real + 1j * ((y.imag + np.pi) % (2 * np.pi) - np.pi)
                M = np.concatenate([np.stack([(2 * S - D).real, np.ones(len(S))], 1), np.stack([(2 * S - D).imag, np.zeros(len(S))], 1)])
                v = np.concatenate([y.real, y.imag])
                sol, *_ = np.linalg.lstsq(M, v, rcond=None)
                r = np.linalg.norm(M @ sol - v)
                melhores.append((r, float(sol[0]), B, C, D, float(sol[1])))
    melhores.sort()
    sols = []
    for r0, lA, B, C, D, lE in melhores[:5]:
        x0 = np.array([lA, B, C, D, lE])
        r = least_squares(lambda x: residuos(F, x), x0, method="lm", xtol=1e-14, ftol=1e-14, max_nfev=200)
        lA, B, C, D, lE = r.x
        sols.append({"A": float(np.exp(lA)), "B": float(B), "C": float(C), "D": float(D), "E": float(np.exp(lE)),
                     "residuo": float(np.linalg.norm(r.fun)), "residuo_na_grade": float(r0)})
    boas = [s for s in sols if s["residuo"] < 1e-8]
    return sols, boas, len(melhores)

def dh_funcao():
    i = mp.mpc(0, 1)
    chi = [0, 1, i, -i, -1]
    chib = [0, 1, -i, i, -1]
    kap = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
    def f(s):
        return ((1 - i * kap) * mp.dirichlet(s, chi) + (1 + i * kap) * mp.dirichlet(s, chib)) / 2
    def a(n):
        return ((1 - i * kap) * chi[n % 5] + (1 + i * kap) * chib[n % 5]) / 2
    return f, a, kap

def main(out):
    t0 = time.time()
    res = {}
    zsols, zboas, nz = recuperar(mp.zeta)
    alvo = {"A": float(mp.sqrt(mp.pi)), "B": 0.5, "C": 0.0, "D": 1.0, "E": 1.0}
    res["zeta"] = {"alvo_classico": alvo, "pontos_de_grade": nz, "refinados": len(zsols), "convergiram": len(zboas),
                   "solucoes_distintas": sorted({(round(s["A"], 9), round(s["B"], 9), round(s["C"], 9), round(s["D"], 9), round(s["E"], 9)) for s in zboas}),
                   "linha_theta = a/b = D/2": sorted({round(s["D"] / 2, 9) for s in zboas})}
    f, a, kap = dh_funcao()
    dsols, dboas, nd = recuperar(f)
    res["davenport_heilbronn"] = {
        "definicao": "f(s) = ((1-iκ) L(s,χ) + (1+iκ) L(s,χ̄))/2, χ mod 5, χ(2)=i, κ = (√(10-2√5)-2)/(√5-1)",
        "kappa": mp.nstr(kap, 15), "pontos_de_grade": nd, "refinados": len(dsols), "convergiram": len(dboas),
        "solucoes_distintas": sorted({(round(s["A"], 9), round(s["B"], 9), round(s["C"], 9), round(s["D"], 9), round(s["E"], 9)) for s in dboas}),
        "alvo_classico": {"A": float(mp.sqrt(mp.pi / 5)), "B": 0.5, "C": 0.5, "D": 1.0, "E": 1.0}}
    rho = mp.findroot(f, mp.mpc(0.808, 85.699))
    res["davenport_heilbronn"].update({
        "zero_fora_da_reta": [mp.nstr(rho.real, 12), mp.nstr(rho.imag, 12)], "|f(rho)|": mp.nstr(abs(f(rho)), 3),
        "zero_simetrico_D-conj(rho)": [mp.nstr(1 - rho.real, 12), mp.nstr(rho.imag, 12)], "|f(1-conj rho)|": mp.nstr(abs(f(1 - mp.conj(rho))), 3),
        "multiplicativo? a2·a3 vs a6": [mp.nstr(a(2) * a(3), 10), mp.nstr(a(6), 10)],
        "a2·a2 vs a4": [mp.nstr(a(2) * a(2), 10), mp.nstr(a(4), 10)]})
    res["zeta_multiplicativo"] = "a_n = 1: a_m a_n = a_mn para todo m,n (produto de Euler)"
    res["teorema_de_Hamburger_1921"] = ("série de Dirichlet com a mesma equação funcional de ζ (e crescimento controlado) é c·ζ: "
                                       "com a estrutura de ζ, os coeficientes a_n também voltam a ser 1")
    res["segundos"] = round(time.time() - t0, 1)
    json.dump(res, open(out, "w"), ensure_ascii=False, indent=1, default=str)
    print(json.dumps(res, ensure_ascii=False, indent=1, default=str))

if __name__ == "__main__":
    main(sys.argv[1])

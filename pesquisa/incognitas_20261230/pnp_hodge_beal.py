"""P vs NP, Hodge e Beal: onde a incógnita é discreta.

PNP: incógnita = expoente c de um algoritmo concreto, T(n) ~ 2^{c n}. Derivada d log2 T / dn por regressão
     (DPLL em 3-SAT aleatório na razão 4.26). P vs NP é sobre TODOS os algoritmos: o número medido não decide.
Hodge: incógnitas = números de Hodge h^{p,q} de hipersuperfícies, extraídos como coeficientes (derivadas na origem)
     da série ((1 - t^{d-1})/(1 - t))^{n+2} (anel jacobiano de Fermat, resíduos de Griffiths). Conferidos pela
     característica de Euler. A conjectura pergunta quais classes racionais em H^{p,p} são algébricas: isso não é um número.
Beal: incógnitas inteiras A, B, C, x, y, z. Invariante fracionário χ = 1/x + 1/y + 1/z - 1 (< 0 => finitude por
     Darmon–Granville para cada assinatura). Busca exaustiva numa caixa: toda solução encontrada tem fator comum.
"""
import json, sys, time, math, random
import numpy as np
import sympy as sp

def dpll_nos(clauses, n):
    nos = 0
    def simplify(cls, lit):
        out = []
        for c in cls:
            if lit in c: continue
            if -lit in c:
                c = [l for l in c if l != -lit]
                if not c: return None
            out.append(c)
        return out
    def solve(cls):
        nonlocal nos
        while True:
            unit = next((c[0] for c in cls if len(c) == 1), None)
            if unit is None: break
            cls = simplify(cls, unit)
            if cls is None: return False
        if not cls: return True
        nos += 1
        cont = {}
        m = min(len(c) for c in cls)
        for c in cls:
            if len(c) == m:
                for l in c: cont[l] = cont.get(l, 0) + 1
        lit = max(cont, key=lambda l: cont[l] + cont.get(-l, 0))
        for v in (lit, -lit):
            s = simplify(cls, v)
            if s is not None and solve(s): return True
        return False
    sat = solve([list(c) for c in clauses])
    return nos, sat

def pnp(seed=1):
    rnd = random.Random(seed)
    tabela = []
    ns = list(range(20, 81, 10))
    for n in ns:
        m = round(4.26 * n)
        nos = []
        for _ in range(30):
            cls = []
            for _ in range(m):
                vs = rnd.sample(range(1, n + 1), 3)
                cls.append([v if rnd.random() < 0.5 else -v for v in vs])
            k, _sat = dpll_nos(cls, n)
            nos.append(max(k, 1))
        tabela.append({"n": n, "mediana_nos": float(np.median(nos))})
    x = np.array([t["n"] for t in tabela]); y = np.log2([t["mediana_nos"] for t in tabela])
    c, d = np.polyfit(x, y, 1)
    return {"algoritmo": "DPLL + propagação unitária + heurística de cláusula mais curta", "razao": 4.26,
            "tabela": tabela, "c_medido (T ~ 2^{c n})": float(c),
            "leitura": "c > 0 mede este algoritmo nestas instâncias; P≠NP exige provar que nenhum algoritmo tem c=0 (ou crescimento polinomial). Isso não sai de medição."}

def hodge():
    t = sp.symbols('t')
    casos = [(1, 3, "cúbica plana (curva elíptica)"), (1, 4, "quártica plana (gênero 3)"), (2, 4, "quártica K3"),
             (2, 5, "quíntica em P^3"), (3, 4, "quártica em P^4"), (3, 5, "quíntica de Calabi–Yau"), (4, 3, "cúbica em P^5")]
    out = []
    for n, d, nome in casos:
        F = sp.expand(((1 - t ** (d - 1)) / (1 - t)) ** (n + 2))
        F = sp.Poly(sp.cancel(F), t)
        coef = lambda k: F.coeff_monomial(t ** k) if k >= 0 else 0
        meio = {}
        for q in range(n + 1):
            p = n - q
            k = (q + 1) * d - (n + 2)
            h = int(coef(k)) + (1 if (n % 2 == 0 and p == q) else 0)
            meio[f"h^{p},{q}"] = h
        b_meio = sum(meio.values())
        chi = sum((-1) ** k * (1 if (k % 2 == 0 and k != n) else 0) for k in range(2 * n + 1)) + (-1) ** n * b_meio
        chi_formula = sp.Rational((1 - d) ** (n + 2) - 1, d) + n + 2
        out.append({"X": nome, "dim": n, "grau": d, "Hodge_meio": meio, "chi_calculado": int(chi), "chi_formula": int(chi_formula),
                    "confere": int(chi) == int(chi_formula),
                    "Hodge conhecido aqui": ("sim: classes (1,1) por Lefschetz" if n <= 2 else
                                             "sim: H^4 de 3-folds por Lefschetz difícil" if n == 3 else
                                             "sim para a cúbica de dimensão 4 (Zucker 1977); 4-folds em geral: aberto")})
    return {"casos": out, "leitura": "os h^{p,q} são valores exatos; a conjectura de Hodge pergunta se cada classe racional (p,p) é combinação de ciclos algébricos — não é um parâmetro numérico a derivar"}

def beal(Amax=150, emax=8):
    pot = {}
    for C in range(2, 10 ** 6):
        if C ** 3 > (Amax ** emax) * 2: break
        v = C ** 3; z = 3
        while v <= (Amax ** emax) * 2:
            pot.setdefault(v, []).append((C, z)); v *= C; z += 1
    sols = []
    potsAB = [(A, x, A ** x) for A in range(1, Amax + 1) for x in range(3, emax + 1)]
    for i, (A, x, a) in enumerate(potsAB):
        for (B, y, b) in potsAB[i:]:
            s = a + b
            if s in pot:
                for (C, z) in pot[s]:
                    sols.append({"A": A, "x": x, "B": B, "y": y, "C": C, "z": z, "mdc": math.gcd(math.gcd(A, B), C)})
    coprimos = [s for s in sols if s["mdc"] == 1]
    assin = []
    for x in range(3, 7):
        for y in range(x, 7):
            for z in range(3, 7):
                chi = sp.Rational(1, x) + sp.Rational(1, y) + sp.Rational(1, z) - 1
                assin.append({"(x,y,z)": [x, y, z], "χ": str(chi)})
    return {"caixa": f"1 <= A,B <= {Amax}, 3 <= x,y <= {emax}, z >= 3", "solucoes": len(sols),
            "exemplos": sols[:8], "solucoes_com_mdc_1": len(coprimos),
            "assinaturas_χ": assin[:12], "χ_max": "0 só em (3,3,3) (Fermat cúbico, Euler); todas as outras têm χ < 0 (caso hiperbólico)",
            "leitura": "busca finita não prova Beal; Darmon–Granville dá finitude por assinatura, não ausência"}

def main(out):
    t0 = time.time()
    res = {"PNP": pnp(), "Hodge": hodge(), "Beal": beal()}
    res["segundos"] = round(time.time() - t0, 1)
    json.dump(res, open(out, "w"), ensure_ascii=False, indent=1)
    print(json.dumps(res, ensure_ascii=False, indent=1)[:6000])

if __name__ == "__main__":
    main(sys.argv[1])

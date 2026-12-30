"""RH pelo resíduo do atlas: distância de Báez-Duarte D_N e os parâmetros p, q, c.

Espaço L^2(0,∞, dt); χ = indicadora de (0,1]; ρ_k(t) = {1/(k t)}.
  b_k = <χ, ρ_k> = (log k + 1 - γ)/k
  G_hk = <ρ_h, ρ_k>  (fórmula de Vasyunin; G(nh,nk) = G(h,k)/n)
  D_N = 1 - b^T G^{-1} b ;  RH <=> D_N -> 0  (critério de Báez-Duarte, ponte B1 do M-Core)

Modelo de taxa do atlas v1.5 (universal.rate):  λ(t) = c / (t^p (log t)^q),  λ_N = log(D_N/D_{N+1})
  resíduo = exp(-∫λ);  zero <=> p<1 ou (p=1 e q<=1)
  recuperação: A = -t λ'/λ ;  q = -t (log t)^2 A' ;  p = A + t log t A' ;  c = λ t^p (log t)^q

Previsão sob RH com zeros simples (Burnol 2002; Báez-Duarte–Balazard–Landreau–Saias 2005):
  D_N ~ C0 / log N, C0 = 2 + γ - log 4π  =>  -log D = log log N + const  =>  λ(t) = 1/(t log t)  =>  p = 1, q = 1, c = 1.
"""
import json, sys, time, math
import mpmath as mp

def V(h, k, cot):
    # V(h,k) = Σ_{m=1}^{k-1} {m h / k} cot(π m / k)
    tot = mp.mpf(0)
    ck = cot[k]
    for m in range(1, k):
        tot += ((m * h) % k) * ck[m]
    return tot / k

def gram_coprime(h, k, cot, L):
    if h == k:
        return L / h
    return (L / 2) * (mp.mpf(1) / h + mp.mpf(1) / k) + mp.mpf(k - h) / (2 * h * k) * mp.log(mp.mpf(h) / k) \
        - mp.pi / (2 * h * k) * (V(h, k, cot) + V(k, h, cot))

def gram_direct(h, k, periods=4000):
    """Checagem independente: ∫_0^∞ {u/h}{u/k} du/u^2 por integração exata por partes + cauda."""
    from math import gcd
    l = h * k // gcd(h, k)
    U = l * periods
    pts = sorted(set([0] + list(range(h, U + 1, h)) + list(range(k, U + 1, k))))
    tot = mp.mpf(min(h, k)) / (h * k)
    mean_num = mp.mpf(0)
    for a, b in zip(pts[1:-1], pts[2:]):
        a_, b_ = mp.mpf(a), mp.mpf(b)
        m, n = a // h, a // k
        tot += (b_ - a_) / (h * k) - (mp.mpf(n) / h + mp.mpf(m) / k) * mp.log(b_ / a_) + m * n * (1 / a_ - 1 / b_)
    # média de {u/h}{u/k} num período (para a cauda ~ média/U)
    per = [p for p in pts if p <= l]
    for a, b in zip(per[:-1], per[1:]):
        m, n = a // h, a // k
        f = lambda u: (u / h - m) * (u / k - n)
        mean_num += mp.quad(f, [a, b])
    mean = mean_num / l
    return tot + mean / U

def run(Nmax, dps):
    mp.mp.dps = dps
    L = mp.log(2 * mp.pi) - mp.euler
    cot = {k: [None] + [mp.cot(mp.pi * m / k) for m in range(1, k)] for k in range(1, Nmax + 1)}
    cache = {}
    def G(i, j):
        g = math.gcd(i, j)
        h, k = i // g, j // g
        if h > k:
            h, k = k, h
        if (h, k) not in cache:
            cache[(h, k)] = gram_coprime(h, k, cot, L)
        return cache[(h, k)] / g
    b = [(mp.log(k) + 1 - mp.euler) / k for k in range(1, Nmax + 1)]
    # Cholesky incremental: G_N = L L^T ; y = L^{-1} b ; D_N = 1 - |y|^2
    Lrows = []
    y = []
    D = [mp.mpf(1)]
    for n in range(Nmax):
        row = []
        for j in range(n):
            s = G(n + 1, j + 1)
            for t in range(j):
                s -= row[t] * Lrows[j][t]
            row.append(s / Lrows[j][j])
        d = G(n + 1, n + 1) - sum(r * r for r in row)
        row.append(mp.sqrt(d))
        Lrows.append(row)
        yn = (b[n] - sum(row[t] * y[t] for t in range(n))) / row[n]
        y.append(yn)
        D.append(D[-1] - yn * yn)
    return D[1:], cache

def main(out, Nmax=200):
    t0 = time.time()
    mp.mp.dps = 30
    checks = []
    Lc = mp.log(2 * mp.pi) - mp.euler
    cot = {k: [None] + [mp.cot(mp.pi * m / k) for m in range(1, k)] for k in range(1, 8)}
    for h, k in [(1, 2), (2, 3), (1, 5), (3, 7)]:
        v = gram_coprime(h, k, cot, Lc)
        dct = gram_direct(h, k)
        checks.append({"h": h, "k": k, "vasyunin": mp.nstr(v, 15), "integral_direta": mp.nstr(dct, 15), "dif": float(abs(v - dct))})
    D_hi, _ = run(Nmax, 80)
    D_lo, _ = run(Nmax, 50)
    estab = max(float(abs(a - b)) for a, b in zip(D_hi, D_lo))
    mp.mp.dps = 30
    D = D_hi
    C0 = 2 + mp.euler - mp.log(4 * mp.pi)
    Ns = list(range(1, Nmax + 1))
    lam = [mp.log(D[i] / D[i + 1]) for i in range(len(D) - 1)]
    # derivada suavizada: c_eff(N) = - d log D / d log log N, regressão em janela [N/2, N]
    def ceff(N):
        xs = [math.log(math.log(n)) for n in range(max(3, N // 2), N + 1)]
        ys = [math.log(float(D[n - 1])) for n in range(max(3, N // 2), N + 1)]
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        sxx = sum((x - mx) ** 2 for x in xs)
        sxy = sum((x - mx) * (yv - my) for x, yv in zip(xs, ys))
        return -sxy / sxx
    # recuperação p,q,c do atlas com λ suavizado: ajuste log λ_N ~ log c - p log N - q log log N em janelas
    def pqc(N):
        rows = []
        for n in range(max(3, N // 2), N):
            lv = float(lam[n - 1])
            if lv > 0:
                rows.append((math.log(n), math.log(math.log(n)), math.log(lv)))
        import numpy as np
        A = np.array([[1.0, -r[0], -r[1]] for r in rows])
        yv = np.array([r[2] for r in rows])
        sol, *_ = np.linalg.lstsq(A, yv, rcond=None)
        return {"c": float(math.exp(sol[0])), "p": float(sol[1]), "q": float(sol[2]), "pontos": len(rows)}
    def pq_integrado(Nlo, Nhi):
        """Forma integrada (suave): -log D_N = K + c * F_q(log N), p = 1;
        F_q(x) = x^(1-q)/(1-q) (q != 1), log x (q = 1).  Ajuste não linear de (K, c, q)."""
        import numpy as np
        from scipy.optimize import curve_fit
        n = np.arange(Nlo, Nhi + 1, dtype=float)
        yv = np.array([-math.log(float(D[i - 1])) for i in range(Nlo, Nhi + 1)])
        x = np.log(n)
        def f(x, K, c, q):
            return K + c * (np.log(x) if abs(q - 1) < 1e-9 else (x ** (1 - q) - 1) / (1 - q))
        sol, cov = curve_fit(f, x, yv, p0=[3.0, 1.0, 1.0], maxfev=20000)
        err = np.sqrt(np.diag(cov))
        return {"faixa_N": [Nlo, Nhi], "K": float(sol[0]), "c": float(sol[1]), "q": float(sol[2]),
                "erro_c": float(err[1]), "erro_q": float(err[2])}
    def condicionamento(Nlo, Nhi):
        import numpy as np
        n = np.arange(Nlo, Nhi, dtype=float)
        A = np.stack([np.ones_like(n), np.log(n), np.log(np.log(n))], axis=1)
        return float(np.linalg.cond(A))
    marcos = [n for n in (1, 2, 5, 10, 20, 50, 100, 150, 200, 300, 400) if n <= Nmax]
    tabela = [{"N": n, "D_N": mp.nstr(D[n - 1], 12), "D_N*logN": mp.nstr(D[n - 1] * mp.log(n), 8) if n > 1 else None,
               "c_eff": round(ceff(n), 4) if n >= 10 else None} for n in marcos]
    neg = sum(1 for l in lam if l <= 0)
    res = {
        "checagem_vasyunin_vs_integral": checks,
        "N_max": Nmax,
        "estabilidade_dps80_vs_dps50": estab,
        "D_1_atlas": "0.8582120513955109",
        "D_1_calculado": mp.nstr(D[0], 16),
        "tabela": tabela,
        "lambda_N_nao_positivos": neg,
        "C0_previsto_sob_RH": mp.nstr(C0, 12),
        "pqc_ajuste_livre_3_parametros": dict(pqc(Nmax), condicionamento_da_matriz=condicionamento(Nmax // 2, Nmax),
                                              nota="p e q não são separáveis numa janela finita: log N e log log N são quase colineares"),
        "q_c_com_p_fixo_1_forma_integrada": [pq_integrado(10, Nmax), pq_integrado(Nmax // 4, Nmax)],
        "pqc_previsto_sob_RH": {"p": 1, "q": 1, "c": 1},
        "classificacao_atlas_no_previsto": "p=1, q=1 cai em zero_condition (p=1 e q<=1) exatamente na fronteira q_critical_at_p1=1",
        "segundos": round(time.time() - t0, 1),
    }
    json.dump(res, open(out, "w"), ensure_ascii=False, indent=1)
    json.dump([mp.nstr(x, 25) for x in D], open(out.replace(".json", "_DN.json"), "w"))
    print(json.dumps(res, ensure_ascii=False, indent=1))

if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 200)

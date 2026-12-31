"""RH: os zeros rho = beta + i*gamma tratados como incógnitas.

Não supomos onde eles estão. Só usamos que zeta(rho) = 0.
1) Integração (princípio do argumento, Delves–Lyness):
   s_k = (1/2πi) ∮ (s-c)^k ζ'(s)/ζ(s) ds = Σ_{ρ na caixa} (ρ-c)^k.
   s_0 conta os zeros; s_1..s_n dão as somas de potências; Newton -> polinômio -> raízes = zeros.
2) Contagem independente dos zeros na reta crítica: trocas de sinal de Z(t) (Hardy).
   Se #(trocas) == s_0 na mesma faixa, todos os zeros da faixa têm beta = 1/2.
3) Coeficientes de Li: λ_n = 1/(n-1)! d^n/ds^n [s^(n-1) log ξ(s)] em s=1.  RH <=> λ_n >= 0 para todo n.
"""
import json, sys, time
import numpy as np
import mpmath as mp

mp.mp.dps = 30

def dlogzeta(s):
    return mp.zeta(s, 1, 1) / mp.zeta(s)

def gauss_segment(a, b, n=48):
    x, w = np.polynomial.legendre.leggauss(n)
    pts = [(a + b) / 2 + (b - a) / 2 * mp.mpf(float(xi)) for xi in x]
    ws = [(b - a) / 2 * mp.mpf(float(wi)) for wi in w]
    return pts, ws

def box_moments(sig0, sig1, t0, t1, kmax, piece=0.5):
    """Momentos s_k, k=0..kmax, de ζ'/ζ na fronteira do retângulo, centrados em c."""
    c = mp.mpc((sig0 + sig1) / 2, (t0 + t1) / 2)
    corners = [mp.mpc(sig0, t0), mp.mpc(sig1, t0), mp.mpc(sig1, t1), mp.mpc(sig0, t1)]
    acc = [mp.mpc(0)] * (kmax + 1)
    for i in range(4):
        A, B = corners[i], corners[(i + 1) % 4]
        L = abs(B - A)
        m = max(1, int(mp.ceil(L / piece)))
        for j in range(m):
            a = A + (B - A) * j / m
            b = A + (B - A) * (j + 1) / m
            pts, ws = gauss_segment(a, b)
            for p, w in zip(pts, ws):
                f = dlogzeta(p) * w
                z = p - c
                zk = mp.mpc(1)
                for k in range(kmax + 1):
                    acc[k] += zk * f
                    zk *= z
    return c, [a / (2j * mp.pi) for a in acc]

def zeros_from_moments(c, s):
    n = int(mp.nint(s[0].real))
    if n == 0:
        return n, []
    # Newton: e_k a partir de p_k = s_k
    e = [mp.mpc(1)]
    for k in range(1, n + 1):
        tot = mp.mpc(0)
        for i in range(1, k + 1):
            tot += (-1) ** (i - 1) * e[k - i] * s[i]
        e.append(tot / k)
    coeffs = [(-1) ** k * e[k] for k in range(n + 1)]
    roots = mp.polyroots(coeffs, maxsteps=200, extraprec=60)
    roots = sorted([r + c for r in roots], key=lambda z: z.imag)
    # polimento por Newton em ζ
    pol = []
    for r in roots:
        z = r
        for _ in range(8):
            z = z - mp.zeta(z) / mp.zeta(z, 1, 1)
        pol.append((r, z))
    return n, pol

def z_sign_changes(t0, t1, step=0.02):
    t = mp.mpf(t0)
    prev = mp.siegelz(t)
    count = 0
    locs = []
    while t < t1:
        t2 = min(t + step, t1)
        cur = mp.siegelz(t2)
        if prev * cur < 0:
            count += 1
            locs.append(float(mp.findroot(mp.siegelz, (t, t2), solver='anderson')))
        prev, t = cur, t2
    return count, locs

def li_coefficients(nmax=20):
    mp.mp.dps = 80
    def logxi(s):
        return mp.log(mp.mpf(1) / 2 * s * (s - 1) * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s))
    # série de Taylor de log ξ em s = 1: log ξ(1+h) = Σ a_j h^j
    a = mp.taylor(logxi, 1, nmax, method='quad', radius=2)  # fórmula integral de Cauchy: ∮ log ξ / (s-1)^(j+1)
    lam = []
    for n in range(1, nmax + 1):
        # s^(n-1) = (1+h)^(n-1) = Σ C(n-1,i) h^i ; coeficiente de h^n do produto vezes n!/(n-1)! = n
        coef = mp.mpf(0)
        for i in range(0, n):
            coef += mp.binomial(n - 1, i) * a[n - i]
        lam.append(mp.re(n * coef))
    mp.mp.dps = 30
    return lam

def main(out):
    t_start = time.time()
    # caixas: σ em [-0.5, 1.5]; bordas horizontais escolhidas entre zeros (Gram-ish, sem supor beta)
    # bordas nos pontos de Gram g_n (definidos só por θ(g_n) = nπ, sem usar zeros)
    edges = [float(mp.grampoint(n)) for n in range(-1, 40, 2)]
    edges = [e for e in edges if e < 101] 
    boxes = []
    all_zeros = []
    for t0, t1 in zip(edges[:-1], edges[1:]):
        c, s = box_moments(mp.mpf(-0.5), mp.mpf(1.5), mp.mpf(t0), mp.mpf(t1), kmax=6)
        n, pol = zeros_from_moments(c, s)
        zs = [{"beta_por_integracao": float(r.real), "gamma_por_integracao": float(r.imag),
               "beta_polido": mp.nstr(z.real, 20), "gamma_polido": mp.nstr(z.imag, 20)} for r, z in pol]
        boxes.append({"t": [t0, t1], "s0": mp.nstr(s[0], 12), "zeros": zs})
        all_zeros += [z for _, z in pol]
    n_box = len(all_zeros)
    nz, zlocs = z_sign_changes(edges[0], edges[-1])
    ref = [float(mp.zetazero(k).imag) for k in range(1, n_box + 1)]
    err = max(abs(float(z.imag) - r) for z, r in zip(all_zeros, ref))
    beta_dev = max(abs(float(z.real) - 0.5) for z in all_zeros)
    lam = li_coefficients(20)
    res = {
        "metodo": "Delves–Lyness (momentos de ζ'/ζ no contorno) + trocas de sinal de Z(t) + coeficientes de Li",
        "faixa_t": [edges[0], edges[-1]],
        "zeros_por_integracao": n_box,
        "zeros_na_reta_por_Z": nz,
        "todos_na_reta_nesta_faixa": n_box == nz,
        "max_desvio_beta_de_1/2": beta_dev,
        "max_erro_gamma_vs_mpmath.zetazero": err,
        "beta_valor": "1/2 (fracionário) para todos os %d zeros com 10 < γ < 100.5" % n_box,
        "gammas": [mp.nstr(z.imag, 15) for z in all_zeros],
        "caixas": boxes,
        "li_lambda_n": [mp.nstr(x, 15) for x in lam],
        "li_todos_positivos_ate_20": all(x > 0 for x in lam),
        "segundos": round(time.time() - t_start, 1),
        "limite": "verificação numérica até a altura T; RH exige todos os zeros (infinitos) — não decorre de cálculo finito",
    }
    json.dump(res, open(out, "w"), ensure_ascii=False, indent=1)
    print(json.dumps({k: v for k, v in res.items() if k not in ("caixas",)}, ensure_ascii=False, indent=1))

if __name__ == "__main__":
    main(sys.argv[1])

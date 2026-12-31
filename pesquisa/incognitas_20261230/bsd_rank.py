"""BSD: o posto r e o termo líder como incógnitas.

Incógnita r = ordem de anulamento de L(E,s) em s=1: deriva-se L até a primeira derivada não nula.
Incógnita w (sinal da equação funcional) = descoberta por uma identidade de integral (teste theta).
Incógnita Ω (período real) = descoberta por integração de dx / (2y + a1 x + a3) sobre E(R).
Incógnita Reg (regulador) = altura canônica, limite h(2^n P)/4^n.
Incógnita #Ш (analítico) = isolada na fórmula BSD: #Ш = L^(r)(1)/r! · T^2 / (Ω · Reg · Π c_p).
"""
import json, sys, time, math
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 30

CURVAS = {
    "11a1": {"a": [0, -1, 1, -10, -20], "N": 11},
    "37a1": {"a": [0, 0, 1, -1, 0], "N": 37},
    "389a1": {"a": [0, 1, 1, -2, 0], "N": 389},
    "5077a1": {"a": [0, 0, 1, -7, 6], "N": 5077},
}

def primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

def ap(a, p):
    a1, a2, a3, a4, a6 = a
    if p == 2:
        cnt = sum(1 for x in range(2) for y in range(2) if (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % 2 == 0)
        return p - cnt
    cnt = 0
    for x in range(p):
        d = ((a1 * x + a3) ** 2 + 4 * (x ** 3 + a2 * x * x + a4 * x + a6)) % p
        if d == 0:
            cnt += 1
        elif pow(d, (p - 1) // 2, p) == 1:
            cnt += 2
    return p - cnt

def an_list(a, N, M):
    ps = primes(M)
    an = [0] * (M + 1); an[1] = 1
    apv = {p: ap(a, p) for p in ps}
    # a_n multiplicativo
    for n in range(2, M + 1):
        m, p = n, None
        for q in ps:
            if q * q > m: break
            if m % q == 0: p = q; break
        if p is None: p = m
        k, pk = 0, 1
        while m % p == 0: m //= p; k += 1; pk *= p
        if N % p == 0:
            apk = apv[p] ** k
        else:
            x0, x1 = 1, apv[p]
            for _ in range(k - 1): x0, x1 = x1, apv[p] * x1 - p * x0
            apk = x1
        an[n] = an[m] * apk
    return an, apv

def theta_w(an, N, t=mp.mpf("1.17")):
    g = lambda u: mp.fsum(an[n] * mp.exp(-2 * mp.pi * n * u / mp.sqrt(N)) for n in range(1, len(an)))
    return g(1 / t) / (t * t * g(t))

def Lfunc(an, N, w):
    sq = mp.sqrt(N)
    def Lam(s):
        tot = mp.mpf(0)
        for n in range(1, len(an)):
            if an[n] == 0: continue
            x = 2 * mp.pi * n / sq
            tot += an[n] * ((sq / (2 * mp.pi * n)) ** s * mp.gammainc(s, x) + w * (sq / (2 * mp.pi * n)) ** (2 - s) * mp.gammainc(2 - s, x))
        return tot
    return lambda s: Lam(s) * (2 * mp.pi / sq) ** s / mp.gamma(s)

def periodo_real(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    raizes = mp.polyroots([4, b2, 2 * b4, b6])
    reais = sorted([r.real for r in raizes if abs(r.imag) < 1e-20], reverse=True)
    e1 = reais[0]
    outras = [r for r in raizes if abs(r - e1) > 1e-20]
    s_, p_ = mp.re(outras[0] + outras[1]), mp.re(outras[0] * outras[1])
    Q = lambda u: (e1 + u * u) ** 2 - s_ * (e1 + u * u) + p_
    omega0 = 2 * mp.quad(lambda u: 1 / mp.sqrt(Q(u)), [0, 1, 10, mp.inf])
    comps = 2 if len(reais) == 3 else 1
    return omega0 * comps, comps

def altura_canonica(a, P, n=10):
    a1, a2, a3, a4, a6 = [Fraction(v) for v in a]
    x, y = Fraction(P[0]), Fraction(P[1])
    out = []
    for k in range(1, n + 1):
        lam = (3 * x * x + 2 * a2 * x + a4 - a1 * y) / (2 * y + a1 * x + a3)
        nu = y - lam * x
        x2 = lam * lam + a1 * lam - a2 - 2 * x
        y = -(lam + a1) * x2 - nu - a3
        x = x2
        h = math.log(max(abs(x.numerator), abs(x.denominator)))
        out.append(h / 4 ** k)
    return out

def torsao_cota(a, N):
    g = 0
    for p in primes(60):
        if N % p == 0 or p == 2: continue
        g = math.gcd(g, p + 1 - ap(a, p))
    return g

def main(out):
    t0 = time.time()
    res = {}
    for nome, cdat in CURVAS.items():
        a, N = cdat["a"], cdat["N"]
        M = int(12 * math.sqrt(N)) + 30
        an, apv = an_list(a, N, M)
        w = theta_w(an, N)
        wr = int(mp.nint(w))
        L = Lfunc(an, N, wr)
        derivs = []
        r = None
        for k in range(0, 5):
            v = mp.diff(L, 1, k) if k > 0 else L(mp.mpf(1))
            derivs.append(mp.nstr(v, 15))
            if r is None and abs(v) > mp.mpf(10) ** -12:
                r = k; lider = v / mp.factorial(k)
                break
        Om, comps = periodo_real(a)
        a1, a2, a3, a4, a6 = a
        b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
        b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
        Delta = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
        T = torsao_cota(a, N)
        item = {"N": N, "a_invariantes": a, "Delta": Delta, "w_por_integral_theta": mp.nstr(w, 12),
                "derivadas_L_em_1": derivs, "posto_analitico_r": r, "termo_lider_L^(r)(1)/r!": mp.nstr(lider, 15),
                "Omega_por_integracao": mp.nstr(Om, 15), "componentes_reais": comps, "torsao_cota_por_gcd": T,
                "a_p_primeiros": {p: apv[p] for p in primes(30)}}
        if nome == "11a1":
            vD = 0; d = abs(Delta)
            while d % N == 0: d //= N; vD += 1
            c = vD if apv[N] == 1 else (2 if vD % 2 == 0 else 1)
            sha = lider * T * T / (Om * c)
            item.update({"c_p": {N: c}, "Sha_analitico": mp.nstr(sha, 12)})
        if nome == "37a1":
            hs = altura_canonica(a, (0, 0), 11)
            hhat = mp.mpf(hs[-1])  # normalização do enunciado BSD (Cremona/LMFDB): lim h(x(2^nP))/4^n
            sha = lider * T * T / (Om * hhat * 1)
            item.update({"altura_h(2^nP)/4^n": [round(v, 10) for v in hs], "Reg=hhat(P)": mp.nstr(hhat, 10),
                         "c_p": {N: 1}, "Sha_analitico": mp.nstr(sha, 10)})
        res[nome] = item
        print(nome, json.dumps(item, ensure_ascii=False)[:600], flush=True)
    res["segundos"] = round(time.time() - t0, 1)
    res["limite"] = ("o posto analítico sai das derivadas; que ele seja igual ao posto algébrico está provado só para r <= 1 "
                     "(Gross–Zagier + Kolyvagin). Para r >= 2 (389a1, 5077a1) é exatamente a parte aberta de BSD.")
    json.dump(res, open(out, "w"), ensure_ascii=False, indent=1)

if __name__ == "__main__":
    main(sys.argv[1])

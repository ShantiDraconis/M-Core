"""Certificado intervalar de D_N (Báez-Duarte), geradores rho_k(x) = {1/(kx)}, k = 1..N, em L^2(0,inf).

G_jk = int_0^inf {t/j}{t/k} dt/t^2,  b_k = (log k + 1 - gamma)/k,  ||chi||^2 = 1,
D_N = 1 - b^T G^{-1} b  (Cholesky em aritmética intervalar; D_{N+1} = D_N - y_{N+1}^2).

G_jk para mdc(j,k)=g: G_jk = G_{j/g,k/g}/g. Para j,k coprimos, L = jk:
  * [0, P L]: integração exata por peças entre múltiplos de j ou de k; em cada peça (s,e),
    f = (t/j - a)(t/k - b) e  int f/t^2 = (e-s)/(jk) - ((a j + b k)/(jk)) log(e/s) + a b (1/s - 1/e).
    A parte racional (e-s)/(jk) soma P; os logs viram  (1/jk) sum_p C_p log p  com C_p inteiro.
  * [P L, inf): por período [pL,(p+1)L], centro c_p=(p+1/2)L, 1/(c+v)^2 = sum_n (n+1)(-v)^n/c^(n+2):
    tail = sum_{n<=K} (n+1)(-1)^n m_n L^-(n+2) zeta(n+2, P+1/2) + R,  m_n = int_0^L f(t)(t-L/2)^n dt,
    |R| <= (4/L)(2P+1)/(2P) (2P+1)^-(K+3) (1 + (2P+1)/(2(K+2))).
  * zeta(s, a) de Hurwitz por Euler-Maclaurin com resto <= 2 x (primeiro termo omitido).
"""
import sys, json
from fractions import Fraction as Fr
from math import gcd
from mpmath import iv, mp

def bernoulli(nmax):
    B = [Fr(0)] * (nmax + 1); B[0] = Fr(1)
    from math import comb
    for m in range(1, nmax + 1):
        B[m] = -sum(comb(m + 1, j) * B[j] for j in range(m)) / (m + 1)
    return B

class Cert:
    def __init__(self, N, P=16, K=44, dps=70, Q=40, MEM=18):
        self.N, self.P, self.K, self.Q, self.MEM = N, P, K, Q, MEM
        iv.dps = dps
        self.B = bernoulli(2 * MEM + 4)
        a = iv.mpf(2 * P + 1) / 2
        self.Z = {s: self.hurwitz(s, a) for s in range(2, K + 3)}
        Lmax = N * (N - 1) if N > 1 else 1
        self.spf = self.sieve(P * max(Lmax, 1) + 1)
        self.logp = {}
        self.G0 = {}

    def sieve(self, n):
        spf = list(range(n + 1))
        i = 2
        while i * i <= n:
            if spf[i] == i:
                for j in range(i * i, n + 1, i):
                    if spf[j] == j: spf[j] = i
            i += 1
        return spf

    def hurwitz(self, s, a):
        Q, m = self.Q, self.MEM
        S = iv.mpf(0)
        for q in range(Q): S += (a + q) ** (-s)
        x0 = a + Q
        S += x0 ** (1 - s) / (s - 1) + x0 ** (-s) / 2
        def term(i):
            poch = 1
            for r in range(2 * i - 1): poch *= (s + r)
            Bi = self.B[2 * i]
            from math import factorial
            return iv.mpf(Bi.numerator) / iv.mpf(Bi.denominator * factorial(2 * i)) * poch * x0 ** (-s - 2 * i + 1)
        for i in range(1, m + 1): S += term(i)
        R = abs(term(m + 1)) * 2
        return S + iv.mpf([-R.b, R.b])

    def log(self, p):
        if p not in self.logp: self.logp[p] = iv.log(iv.mpf(p))
        return self.logp[p]

    def gram_coprime(self, j, k):
        if (j, k) in self.G0: return self.G0[(j, k)]
        P, K = self.P, self.K
        L = j * k
        pts = sorted(set(range(0, P * L + 1, j)) | set(range(0, P * L + 1, k)))
        logc = {}   # inteiro t -> numerador inteiro do coeficiente de log t (sobre jk)
        invc = {}   # inteiro t -> coeficiente inteiro de 1/t
        for s, e in zip(pts, pts[1:]):
            a, b = s // j, s // k
            if a or b:
                c = a * j + b * k
                logc[e] = logc.get(e, 0) - c
                logc[s] = logc.get(s, 0) + c
                ab = a * b
                if ab:
                    invc[s] = invc.get(s, 0) + ab
                    invc[e] = invc.get(e, 0) - ab
        C = {}
        for t, c in logc.items():
            if c == 0: continue
            x = t
            while x > 1:
                p = self.spf[x]; x //= p
                C[p] = C.get(p, 0) + c
        val = iv.mpf(P)
        lp = iv.mpf(0)
        for p, c in C.items():
            if c: lp += c * self.log(p)
        val += lp / L
        for t, c in invc.items():
            if c: val += iv.mpf(c) / t
        # momentos de um período, w = 2v = 2t - L inteiro
        per = [x for x in pts if x <= L]
        T1 = [0] * (K + 1); T2 = [0] * (K + 1); T3 = [0] * (K + 1)
        for s, e in zip(per, per[1:]):
            a, b = s // j, s // k
            w0, w1 = 2 * s - L, 2 * e - L
            cb = L - a * j - b * k
            cd = (k - 2 * a) * (j - 2 * b)
            p0, p1 = w0, w1   # potências n+1
            for n in range(K + 1):
                d1 = p1 - p0
                d2 = p1 * w1 - p0 * w0
                d3 = d2 * 0 + p1 * w1 * w1 - p0 * w0 * w0
                T3[n] += cd * d1; T2[n] += cb * d2; T1[n] += d3
                p0 *= w0; p1 *= w1
        tail = iv.mpf(0)
        for n in range(K + 1):
            mn = (Fr(T1[n], L * 2 ** (n + 3) * (n + 3)) + Fr(T2[n], L * 2 ** (n + 2) * (n + 2))
                  + Fr(T3[n], 4 * 2 ** (n + 1) * (n + 1)))
            coef = (n + 1) * (-1) ** n * mn / Fr(L) ** (n + 2)
            tail += iv.mpf(coef.numerator) / iv.mpf(coef.denominator) * self.Z[n + 2]
        R = iv.mpf(4) / L * iv.mpf(2 * P + 1) / (2 * P) * iv.mpf(2 * P + 1) ** (-(K + 3)) * (1 + iv.mpf(2 * P + 1) / (2 * (K + 2)))
        val += tail + iv.mpf([-R.b, R.b])
        self.G0[(j, k)] = val
        return val

    def G(self, j, k):
        g = gcd(j, k); a, b = sorted((j // g, k // g))
        return self.gram_coprime(a, b) / g

    def run(self, verbose=True):
        N = self.N
        gam = iv.euler
        b = [(self.log(k) if k > 1 else iv.mpf(0)) + 1 - gam for k in range(1, N + 1)]
        b = [b[i] / (i + 1) for i in range(N)]
        Lc = [[None] * N for _ in range(N)]
        y = [None] * N
        D = [None] * (N + 1); D[0] = iv.mpf(1)
        out = []
        for i in range(N):
            for jj in range(i + 1):
                s = self.G(i + 1, jj + 1)
                for kk in range(jj): s -= Lc[i][kk] * Lc[jj][kk]
                if jj == i:
                    if not (s.a > 0): raise RuntimeError(f"pivô não positivo certificado em i={i+1}: {s}")
                    Lc[i][i] = iv.sqrt(s)
                else:
                    Lc[i][jj] = s / Lc[jj][jj]
            s = b[i]
            for kk in range(i): s -= Lc[i][kk] * y[kk]
            y[i] = s / Lc[i][i]
            D[i + 1] = D[i] - y[i] ** 2
            if verbose and (i + 1) % 10 == 0:
                print(i + 1, D[i + 1], file=sys.stderr, flush=True)
        return D, y

if __name__ == "__main__":
    N = int(sys.argv[1]); P = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    K = int(sys.argv[3]) if len(sys.argv) > 3 else 44; dps = int(sys.argv[4]) if len(sys.argv) > 4 else 70
    c = Cert(N, P, K, dps)
    g11 = c.G(1, 1)
    print("G11", g11, "ref log2pi-gamma-1", iv.log(2 * iv.pi) - iv.euler - 1)
    D, y = c.run()
    print("D1", D[1])
    for n in range(1, N + 1): print(n, D[n].a, D[n].b)

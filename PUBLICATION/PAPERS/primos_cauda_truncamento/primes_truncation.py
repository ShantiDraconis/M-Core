#!/usr/bin/env python3
"""Primos + truncamento + cauda, na forma em que isso é usado de verdade.
A) RH: ψ(x) = Σ_{p^k ≤ x} log p.  A RH equivale a |ψ(x) − x| = O(√x · log²x):
   a cauda tem tamanho x^(1/2) em todo limite x.
B) BSD: produto truncado sobre os primos ∏_{p ≤ X} N_p/p cresce como C·(log X)^r,
   onde r é o posto da curva (a observação original de Birch e Swinnerton-Dyer)."""
import math
import numpy as np

def sieve(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]

# ---------------- A) RH: a cauda de ψ(x) ----------------
X = 10**7
P = sieve(X)
lam = np.zeros(X + 1)                       # von Mangoldt Λ(n)
for p in P:
    lp = math.log(p); q = int(p)
    while q <= X:
        lam[q] = lp; q *= p
psi = np.cumsum(lam)
print("== A) RH: tamanho da cauda ψ(x) − x em vários limites x")
print(f"   {'x':>10} {'ψ(x) − x':>12} {'(ψ−x)/√x':>10} {'(ψ−x)/x^0.6':>12}")
for e in range(3, 8):
    for m in (1, 3):
        x = m * 10**e
        if x > X: break
        d = psi[x] - x
        print(f"   {x:>10} {d:>12.1f} {d/math.sqrt(x):>10.3f} {d/x**0.6:>12.4f}")
xs = np.arange(100, X + 1, 97)
r = np.abs(psi[xs] - xs) / np.sqrt(xs)
print(f"   max |ψ(x)−x|/√x em 100 ≤ x ≤ 10^7 (amostra): {r.max():.3f}   (limite sob RH, Schoenfeld: log²x/(8π) ≈ {math.log(X)**2/(8*math.pi):.1f})")

# ---------------- B) BSD: produto truncado sobre primos ----------------
# curvas y² + a1·xy + a3·y = x³ + a2·x² + a4·x + a6  com posto conhecido
curves = {
    "posto 0  y²=x³−x        (32a2)":   (0, 0, 0, -1, 0, 32),
    "posto 1  y²+y=x³−x      (37a1)":   (0, 0, 1, -1, 0, 37),
    "posto 2  y²+y=x³+x²−2x  (389a1)":  (0, 1, 1, -2, 0, 389),
    "posto 3  y²+y=x³−7x+6   (5077a1)": (0, 0, 1, -7, 6, 5077),
}
PB = sieve(60000)
def count_points(a1, a2, a3, a4, a6, p):
    x = np.arange(p, dtype=np.int64)
    # completa o quadrado (p ímpar): (2y + a1x + a3)² = 4(x³+a2x²+a4x+a6) + (a1x+a3)²
    rhs = (4 * ((x * x % p * x + a2 * x * x + a4 * x + a6) % p) + (a1 * x + a3) ** 2) % p
    sq = np.bincount((x * x) % p, minlength=p)          # nº de soluções de v² = c
    return 1 + int(sq[rhs].sum())                       # + ponto no infinito
print("\n== B) BSD: ∏_{p≤X} N_p/p  ~  C·(log X)^r   (inclinação em log-log = posto)")
for name, (a1, a2, a3, a4, a6, cond) in curves.items():
    logprod, pts = 0.0, []
    checkpoints = {1000, 3000, 10000, 30000, 60000}
    for p in PB:
        p = int(p)
        if p == 2 or cond % p == 0: continue            # só primos de boa redução, p ímpar
        logprod += math.log(count_points(a1, a2, a3, a4, a6, p) / p)
        nxt = [c for c in checkpoints if c <= p]
        for c in nxt:
            pts.append((math.log(math.log(c)), logprod)); checkpoints.discard(c)
    for c in sorted(checkpoints):                       # cortes acima do último primo (ex.: 60000)
        pts.append((math.log(math.log(c)), logprod))
    xs_, ys_ = np.array([a for a, _ in pts]), np.array([b for _, b in pts])
    slope = np.polyfit(xs_, ys_, 1)[0]
    print(f"   {name}: inclinação estimada = {slope:5.2f}   (posto real {name.split()[1]})"
          f"   log∏ nos cortes 1k/3k/10k/30k/60k: {[round(float(b), 3) for b in ys_]}")

# ---------------- C) Padrões que valem em todo limite testado e são FALSOS ----------------
from scipy.special import expi
print("\n== C) Controle: padrões que valem em todo limite calculado e mesmo assim são falsos")
mu = np.ones(X + 1, dtype=np.int8)                      # Möbius μ(n)
for p in P:
    p = int(p)
    mu[p::p] *= -1
    if p * p <= X: mu[p*p::p*p] = 0
M = np.cumsum(mu[1:].astype(np.int64))                  # M[x-1] = Σ_{n≤x} μ(n)
xs = np.arange(1000, X + 1)
print(f"   Mertens: max |M(x)|/√x em 10^3 ≤ x ≤ 10^7 = {(np.abs(M[xs-1]) / np.sqrt(xs)).max():.3f}  (< 1 em todo x testado;"
      f" a conjectura |M(x)| < √x é FALSA — Odlyzko–te Riele 1985)")
pi_cnt = np.cumsum(np.isin(np.arange(X + 1), P))
for x in (10**3, 10**4, 10**5, 10**6, 10**7):
    li = expi(math.log(x)) - expi(math.log(2))
    print(f"   x={x:>9}: li(x) − π(x) = {li - pi_cnt[x]:9.1f}  (> 0)")
print("   π(x) < li(x) em todo x calculado até hoje, mas Littlewood (1914) provou que o sinal troca infinitas vezes;"
      " a primeira troca fica abaixo de ~1,4×10^316")

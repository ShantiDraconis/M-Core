#!/usr/bin/env python3
"""Observed check (not a proof) of the Toeplitz condensation on the concrete Xi coefficients.

a_n = 2 * int_0^inf Phi(u) u^(2n) / (2n)! du, with
Phi(u) = sum_{k>=1} (2 pi^2 k^4 e^{9u} - 3 pi k^2 e^{5u}) exp(-pi k^2 e^{4u}),
so that 2*int_0^inf Phi(u) cos(zu) du = (1/4) Xi(z/2) = sum_n (-1)^n a_n z^(2n). These a_n are
ATK.XiTP.aXi(n) times c * r^n with c = 1/4, r = 1/4 > 0; the Toeplitz minors, cD3 and the gap
b^2 - 2ac are invariant in sign under a_n -> c r^n a_n (diagonal similarity), so every sign below
is the sign for aXi.

For every window (a,b,c,d,e) = (a_{n},...,a_{n+4}) it evaluates
  cD3 = (c^2 - b d)^2 - (b^2 - a c)(d^2 - c e)       (ATK.XiTP.toeplitz_three_condensation)
  m3  = b^3 - 2 a b c + a^2 d                        (ATK.XiTP.contiguous_minor_three_polynomial)
  gap = b^2 - 2 a c                                  (hypothesis of ATK.XiTP.minor_three_pos_of_gap)
  t2  = d^2 - c e                                    (hypothesis of toeplitz_three_full_nonneg)
and prints a JSON record. usage: xi_condensation.py NMAX DPS
"""
import json
import sys

import mpmath as mp


def phi(u, K=5):
    s = mp.mpf(0)
    for k in range(1, K + 1):
        s += (2 * mp.pi**2 * k**4 * mp.e**(9 * u) - 3 * mp.pi * k**2 * mp.e**(5 * u)) * mp.e**(-mp.pi * k**2 * mp.e**(4 * u))
    return s


def coeff(n):
    f = lambda u: phi(u) * u**(2 * n)
    return 2 * mp.quad(f, [0, 0.125, 0.25, 0.5, 1, 1.5, 2.5]) / mp.factorial(2 * n)


def main(nmax, dps):
    mp.mp.dps = dps
    a = [coeff(n) for n in range(nmax + 5)]
    rows = []
    for n in range(nmax + 1):
        A, B, C, D, E = a[n:n + 5]
        cd3 = (C**2 - B * D)**2 - (B**2 - A * C) * (D**2 - C * E)
        rows.append({
            "n": n,
            "cD3_sign": int(mp.sign(cd3)),
            "cD3_rel": mp.nstr(cd3 / C**4, 8),
            # m3 = det[[b,a,0],[c,b,a],[d,c,b]] is a Toeplitz minor of (a_k) only when the 0 is
            # a_{-1}, i.e. for the window n = 0; for n > 0 it is not a minor and is not reported.
            "m3_sign": int(mp.sign(B**3 - 2 * A * B * C + A**2 * D)) if n == 0 else None,
            "gap_sign": int(mp.sign(B**2 - 2 * A * C)),
            "turan_de_sign": int(mp.sign(D**2 - C * E)),
        })
    out = {
        "schema": "mcore.xi-condensation.v1",
        "status": "OBSERVED (CONVERGING), not a kernel proof",
        "dps": dps,
        "a_n_first": [mp.nstr(x, 12) for x in a[:6]],
        "windows": rows,
        "all_cD3_nonneg": all(r["cD3_sign"] >= 0 for r in rows),
        "m3_window0_pos": rows[0]["m3_sign"] == 1,
        "all_gap_nonneg": all(r["gap_sign"] >= 0 for r in rows),
        "all_turan_pos": all(r["turan_de_sign"] > 0 for r in rows),
    }
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))

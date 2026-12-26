# Newman analytic delta

For u >= 0, k >= 1, k² exp(4u) >= (k² + exp(4u))/2. Hence |Phi(u)| <= C exp(9u - pi exp(4u)/2), where C=(2pi²+3pi) sum_{k>=1} k^4 exp(-pi k²/2) is finite by the ratio test.

For every compact z-region |Im z| <= R and derivative order m, the integrand derivative is bounded by C u^m exp(t u² +(9+R)u - pi exp(4u)/2). This is integrable: for sufficiently large u the exponent including m log u is <= -u, by exponential domination of polynomials. On bounded intervals the majorant is continuous. Phi is measurable as a pointwise limit of continuous partial sums. Dominated holomorphic differentiation gives H_t entire and H_t^(m)(z)= integral over u>0 of exp(tu²) Phi(u) u^m cos(zu+m*pi/2).

The same argument locally uniformly in t establishes continuity in t locally uniformly in z, needed for Hurwitz. To prove closedness of the real-zero locus, additionally show H_t is not identically zero (e.g. Phi(u)>0 for u>=0, hence H_t(0)>0). Hurwitz on disks disjoint from the real axis then excludes nonreal zeros at a limit of admissible t.

Status: mathematical argument, not kernel checked. No registry closures. Formalization requires exact Mathlib dominated differentiation and Hurwitz interfaces. No RH assumption.

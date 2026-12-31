# Actual primitive difference: full odd-prime-power order spectrum

For a positive primitive solution a^x+b^y=c^z (b≥2, a>0, x,y>0, gcd(a,b)=1), write g=gcd(y,z), B=b^(y/g), C=c^(z/g), and D=a^x. All operations occur on the original natural powers.

For each odd prime power m=p^j>1 dividing g, the previously certified ramified fresh-prime factor theorem applies at the j-th factor of C^m−B^m. Its fresh prime r divides D and does not divide C^(p^(j−1))−B^(p^(j−1)). Reduction in ZMod r shows the multiplicative order of the original ratio C/B is exactly p^j=m. Hence m divides r−1. Two unequal prime powers cannot use the same r because the ratio and its order are the same object. The entire odd prime-power divisor set yields injective actual prime channels in a.

Thus:
  a ≥ ∏_{m | g, m odd, m an actual prime power >1} (m+1).

This is stronger than the previous support count alone, is valid also for ramified shared orders, retains cross-prime products, and has no arbitrary coefficients. The analogous other difference follows by swapping a,b. The additive sign spectrum is a further possible route; current theorem doesn't cover it. Pairwise-coprime exponent triples and small divisors can survive, so no universal exclusion or Beal witness is asserted.

Certified terms:
- ATK.BealFreshPrimeOrderSpectrum.difference_fresh_order
- ATK.BealFreshPrimeOrderSpectrum.actual_stage_prime_order
- ATK.BealFreshPrimeOrderSpectrum.actual_stage_prime_congruence
- ATK.BealFreshPrimeOrderSpectrum.actual_prime_power_order_spectrum
- ATK.BealFreshPrimeOrderSpectrum.actual_prime_power_product_bound
- ATK.BealFreshPrimeOrderSpectrum.actual_beal_prime_power_product_bound
- ATK.BealFreshPrimeOrderSpectrum.actual_prime_power_divisor_channel
- ATK.BealFreshPrimeOrderSpectrum.actual_all_odd_prime_power_spectrum
- ATK.BealFreshPrimeOrderSpectrum.actual_all_odd_prime_power_product_bound
- ATK.BealFreshPrimeOrderSpectrum.actual_gcd_odd_prime_power_product_bound

All 10 Lean declarations and leanchecker passed. First broad-import attempt stalled; replacement by strict imports and native Mathlib `orderOf_eq_prime_pow` was independently validated. This avoids relying on a synthetic order condition.

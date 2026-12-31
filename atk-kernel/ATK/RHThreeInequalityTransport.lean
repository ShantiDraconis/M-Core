import Mathlib

/-!
Abstract real-valued comparison operator.
Motivated by the norm, dimension, index and covolume comparison in
New.Reduction.MainInequality.star_inequality (Alpöge / Claude).
This does not construct theta lifts or prove the input inequalities.
-/
namespace ATK.RHThreeInequalityTransport

theorem exact_bound (m R d n M L δ c : ℝ)
    (hn : 0 < n)
    (upper : c ≤ n * (M - m * R + L))
    (lower : d * (M - 3 * L) ≤ c + 2 * δ) :
    m * R ≤ ((n - d) * M + (n + 3*d) * L + 2*δ) / n := by
  apply (le_div_iff₀ hn).2
  nlinarith

theorem normalized_bound (m R d n M L δ I η c : ℝ)
    (hd : 0 < d) (hη : η < 1)
    (hn_le : n ≤ d) (hn_fill : (1-η)*d ≤ n)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hI : 0 ≤ I)
    (hδ : δ ≤ d*I)
    (upper : c ≤ n * (M-m*R+L))
    (lower : d*(M-3*L) ≤ c+2*δ) :
    m * R ≤ (4*L+2*I)/(1-η) := by
  have hfill : 0 < 1-η := by linarith
  have hn : 0 < n := lt_of_lt_of_le (mul_pos hfill hd) hn_fill
  have hraw : n * (m*R) ≤ d*(4*L+2*I) := by
    have hm := mul_nonneg (sub_nonneg.mpr hn_le) hM
    have hl := mul_nonneg (sub_nonneg.mpr hn_le) hL
    nlinarith
  by_cases hR : 0 ≤ m*R
  · apply (le_div_iff₀ hfill).2
    apply le_of_mul_le_mul_right ?_ hd
    have hh := mul_le_mul_of_nonneg_right hn_fill hR
    nlinarith
  · have hb : 0 ≤ (4*L+2*I)/(1-η) := div_nonneg (by linarith) hfill.le
    exact le_trans (le_of_lt (lt_of_not_ge hR)) hb

#print axioms exact_bound
#print axioms normalized_bound
end ATK.RHThreeInequalityTransport

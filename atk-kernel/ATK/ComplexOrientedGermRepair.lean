import ATK.IndeterminateProductRepair
import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.ZetaZeros

open Filter Topology Set
namespace ATK.ComplexOrientedGermRepair
open ATK.Indeterminacy

/-- A nonzero leading complex coefficient and a signed integral order. -/
structure Germ where
  a : ℂ
  m : ℤ
  a_ne : a ≠ 0

noncomputable def eval (p : Germ) (t : ℝ) : ℂ := p.a * (t : ℂ) ^ p.m
noncomputable def modulus (p : Germ) : Ponto := ⟨‖p.a‖, p.m, norm_ne_zero_iff.mpr p.a_ne⟩
noncomputable def direction (p : Germ) : ℂ := p.a / (‖p.a‖ : ℂ)

theorem magnitude (p : Germ) {t : ℝ} (ht : 0 < t) :
    ‖eval p t‖ = (modulus p).germe t := by
  simp [eval, modulus, Ponto.germe, norm_mul, Complex.norm_zpow, abs_of_pos ht]

theorem direction_unit (p : Germ) : ‖direction p‖ = 1 := by
  simp [direction, norm_div, abs_of_nonneg (norm_nonneg p.a), p.a_ne]

theorem zero_limit (p : Germ) (h : 0 < p.m) :
    Tendsto (eval p) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (Ponto.estado_zero_tendsto (modulus p) h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (magnitude p ht).symm

theorem pole_norm_inf (p : Germ) (h : p.m < 0) :
    Tendsto (fun t => ‖eval p t‖) (𝓝[>] 0) atTop := by
  refine (Ponto.estado_infinito_tendsto (modulus p) h (norm_pos_iff.mpr p.a_ne)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (magnitude p ht).symm

theorem finite_limit (p : Germ) (h : p.m = 0) :
    Tendsto (eval p) (𝓝[>] 0) (𝓝 p.a) := by
  have he : eval p = fun _ : ℝ => p.a := by funext t; simp [eval, h]
  rw [he]
  exact tendsto_const_nhds

/-- Multiplication transports phase and sums orders. -/
noncomputable def mul (p q : Germ) : Germ :=
  ⟨p.a * q.a, p.m + q.m, mul_ne_zero p.a_ne q.a_ne⟩

theorem mul_eval (p q : Germ) {t : ℝ} (ht : t ≠ 0) :
    eval (mul p q) t = eval p t * eval q t := by
  simp only [eval, mul, zpow_add₀ (Complex.ofReal_ne_zero.mpr ht)]
  ring

theorem mul_direction (p q : Germ) : direction (mul p q) = direction p * direction q := by
  simp only [direction, mul, norm_mul, Complex.ofReal_mul]
  ring

theorem balanced_complex_product (p q : Germ) (h : p.m + q.m = 0) :
    Tendsto (fun t => eval p t * eval q t) (𝓝[>] 0) (𝓝 (p.a * q.a)) := by
  refine (finite_limit (mul p q) h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_eval p q (ne_of_gt ht)

/-- The actual zeta function is not locally identically zero at any regular point. -/
theorem zeta_order_finite {z : ℂ} (hz : z ≠ 1) : analyticOrderAt riemannZeta z ≠ ⊤ := by
  intro h
  have he : riemannZeta =ᶠ[𝓝 z] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp h
  have hzero := analyticOn_riemannZeta.eqOn_of_preconnected_of_eventuallyEq
    (g := (0 : ℂ → ℂ)) analyticOnNhd_const
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (z₀ := z) (by simpa) he (x := 0) (by simp)
  rw [riemannZeta_zero] at hzero
  norm_num at hzero

/-- The order is positive at every genuine zero; the normalized coefficient is nonzero. -/
theorem zeta_zero_factor {z : ℂ} (hz : z ≠ 1) (hzero : riemannZeta z = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
      riemannZeta =ᶠ[𝓝 z] fun w => (w - z) ^ n * g w := by
  have ha : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa)
  have hf := zeta_order_finite hz
  obtain ⟨g, hg, hn, he⟩ := ha.analyticOrderAt_ne_top.mp hf
  refine ⟨analyticOrderNatAt riemannZeta z, ?_, g, hg, hn, ?_⟩
  · by_contra h
    have h0 : analyticOrderNatAt riemannZeta z = 0 := by omega
    have hh := (Nat.cast_analyticOrderNatAt hf)
    rw [h0, Nat.cast_zero] at hh
    exact ((ha.analyticOrderAt_ne_zero).mpr hzero) hh.symm
  · simpa [smul_eq_mul] using he

/-- Exact normalized local limit at any genuine zero of zeta. -/
theorem zeta_zero_normalized_limit {z : ℂ} (hz : z ≠ 1) (hzero : riemannZeta z = 0) :
    ∃ (n : ℕ) (a : ℂ), 0 < n ∧ a ≠ 0 ∧
      Tendsto (fun w => riemannZeta w / (w-z)^n) (𝓝[≠] z) (𝓝 a) := by
  obtain ⟨n, hn, g, hg, ha, he⟩ := zeta_zero_factor hz hzero
  refine ⟨n, g z, hn, ha, ?_⟩
  refine (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hne
  change w ≠ z at hne
  rw [hw]
  field_simp [sub_ne_zero.mpr hne]

end ATK.ComplexOrientedGermRepair
#print axioms ATK.ComplexOrientedGermRepair.magnitude
#print axioms ATK.ComplexOrientedGermRepair.direction_unit
#print axioms ATK.ComplexOrientedGermRepair.zero_limit
#print axioms ATK.ComplexOrientedGermRepair.pole_norm_inf
#print axioms ATK.ComplexOrientedGermRepair.finite_limit
#print axioms ATK.ComplexOrientedGermRepair.mul_eval
#print axioms ATK.ComplexOrientedGermRepair.mul_direction
#print axioms ATK.ComplexOrientedGermRepair.balanced_complex_product
#print axioms ATK.ComplexOrientedGermRepair.zeta_order_finite
#print axioms ATK.ComplexOrientedGermRepair.zeta_zero_factor
#print axioms ATK.ComplexOrientedGermRepair.zeta_zero_normalized_limit

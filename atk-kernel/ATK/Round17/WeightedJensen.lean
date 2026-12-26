import ATK.BLProva
open Complex Set Metric Filter Topology MeromorphicOn
open scoped Real
namespace ATK.Round17
open ATK.BLJensen
open Function

/-- Weighted Jensen with actual multiplicities, not merely cardinality. -/
theorem weighted_zeros_zeta_le {c : ℂ} {r R : ℝ} {S : Set ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (h1 : (1 : ℂ) ∉ closedBall c R)
    (hc : riemannZeta c ≠ 0) (hS : S.Finite)
    (hSb : S ⊆ closedBall c r) (hz : ∀ u ∈ S, riemannZeta u = 0) :
    (∑ u ∈ hS.toFinset, (analyticOrderNatAt riemannZeta u : ℝ)) * Real.log (R / r) ≤
      Real.circleAverage (fun z => Real.log ‖riemannZeta z‖) c R - Real.log ‖riemannZeta c‖ := by
  classical
  have han : AnalyticOnNhd ℂ riemannZeta (closedBall c R) :=
    analyticOn_riemannZeta.mono fun z hz h => h1 (by rw [Set.mem_singleton_iff] at h; rwa [← h])
  have hanr : AnalyticOnNhd ℂ riemannZeta (closedBall c r) := han.mono (closedBall_subset_closedBall r_lt_R.le)
  set d : ℂ → ℝ := fun u => (MeromorphicOn.divisor riemannZeta (closedBall c r) u : ℝ) with hd
  have hsupp : (Function.support d).Finite :=
    ((MeromorphicOn.divisor riemannZeta (closedBall c r)).finiteSupport (isCompact_closedBall ..)).subset fun u h => by
      simp only [Function.mem_support, ne_eq, hd] at h ⊢
      intro h'; exact h (by rw [h']; simp)
  have hnn : ∀ u, 0 ≤ d u := fun u => by
    simp only [hd]; exact_mod_cast hanr.divisor_nonneg u
  have heq : ∀ u ∈ S, (analyticOrderNatAt riemannZeta u : ℝ) = d u := by
    intro u hu
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (zeta_order_ne_top fun h =>
      h1 (closedBall_subset_closedBall r_lt_R.le (h ▸ hSb hu)))
    simp only [hd, analyticOrderNatAt]
    rw [hanr.divisor_apply (hSb hu), ← hn]
    simp
  have hSs : S ⊆ Function.support d := fun u hu => by
    simp only [Function.mem_support]
    have hn : 1 ≤ d u := by
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (zeta_order_ne_top fun h =>
        h1 (closedBall_subset_closedBall r_lt_R.le (h ▸ hSb hu)))
      have hne : analyticOrderAt riemannZeta u ≠ 0 :=
        (hanr u (hSb hu)).analyticOrderAt_ne_zero.mpr (hz u hu)
      have hn0 : n ≠ 0 := by intro h; apply hne; rw [← hn, h]; rfl
      simp only [hd]
      rw [hanr.divisor_apply (hSb hu), ← hn]
      simp only [ENat.map_natCast, WithTop.untop₀_coe]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    linarith
  have hsum : (∑ u ∈ hS.toFinset, (analyticOrderNatAt riemannZeta u : ℝ)) ≤ ∑ᶠ u, d u := by
    rw [finsum_eq_sum_of_support_subset d (s := hsupp.toFinset) (by simp)]
    calc (∑ u ∈ hS.toFinset, (analyticOrderNatAt riemannZeta u : ℝ)) = ∑ u ∈ hS.toFinset, d u :=
      Finset.sum_congr rfl fun u hu => heq u (by simpa using hu)
    _ ≤ ∑ u ∈ hsupp.toFinset, d u :=
      Finset.sum_le_sum_of_subset_of_nonneg (by
        intro u hu; simp only [Set.Finite.mem_toFinset] at hu ⊢; exact hSs hu)
        fun u _ _ => hnn u
  calc _ ≤ (∑ᶠ u, d u) * Real.log (R / r) :=
      mul_le_mul_of_nonneg_right hsum (Real.log_pos ((one_lt_div r_pos).mpr r_lt_R)).le
    _ ≤ _ := sum_divisor_mul_log_le r_pos r_lt_R han hc
open ATK.BLProva
open MeasureTheory
theorem weighted_jensen_y {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {y : ℝ} (hy : 2 ≤ y) {S : Set ℂ}
    (hS : S.Finite)
    (hSz : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 1 / 2 + δ < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - y| ≤ δ / 2) :
    (∑ u ∈ hS.toFinset, (analyticOrderNatAt riemannZeta u : ℝ)) * Real.log ((3 / 2 - δ / 2) / (3 / 2 - 3 * δ / 4)) ≤
      Real.circleAverage (fun z => ‖riemannZeta z‖ ^ 2) (2 + (y : ℂ) * I) (3 / 2 - δ / 2) -
        Real.log (2 - Real.pi ^ 2 / 6) := by
  set c : ℂ := 2 + (y : ℂ) * I with hc
  set R : ℝ := 3 / 2 - δ / 2 with hR
  set r : ℝ := 3 / 2 - 3 * δ / 4 with hr
  have r_pos : 0 < r := by rw [hr]; linarith
  have r_lt : r < R := by rw [hr, hR]; linarith
  have R_pos : 0 < R := r_pos.trans r_lt
  have h1 : (1 : ℂ) ∉ closedBall c R := by
    intro h
    rw [mem_closedBall, dist_eq_norm] at h
    have := Complex.abs_im_le_norm (1 - c)
    have him : (1 - c).im = -y := by simp [hc]
    rw [him, abs_neg, abs_of_pos (by linarith)] at this
    linarith
  have hc0 : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [hc])
  have hSb : S ⊆ closedBall c r := fun ρ hρ => by
    obtain ⟨-, a, b, d⟩ := hSz ρ hρ
    exact zeros_na_bola hδ hδ1 a b d
  have hJ := weighted_zeros_zeta_le r_pos r_lt h1 hc0 hS hSb (fun ρ hρ => (hSz ρ hρ).1)
  -- média de log ≤ média de |ζ|²
  have hsph : sphere c |R| ⊆ ({1}ᶜ : Set ℂ) := by
    intro z hz hz1
    apply h1
    rw [Set.mem_singleton_iff] at hz1
    rw [← hz1]
    rw [abs_of_pos R_pos] at hz
    exact sphere_subset_closedBall hz
  have han : AnalyticOnNhd ℂ riemannZeta (sphere c |R|) :=
    analyticOn_riemannZeta.mono hsph
  have hlogI : CircleIntegrable (fun z => Real.log ‖riemannZeta z‖) c R :=
    han.meromorphicOn.circleIntegrable_log_norm
  have hsqI : CircleIntegrable (fun z => ‖riemannZeta z‖ ^ 2) c R := by
    apply ContinuousOn.circleIntegrable'
    intro z hz
    exact ((han z hz).continuousAt.norm.pow 2).continuousWithinAt
  have hmono := Real.circleAverage_mono hlogI hsqI fun z _ => log_le_sq _ (norm_nonneg _)
  have hlb : Real.log (2 - Real.pi ^ 2 / 6) ≤ Real.log ‖riemannZeta c‖ :=
    Real.log_le_log dois_menos_pos (zeta_dois_lb y)
  linarith


end ATK.Round17
#print axioms ATK.Round17.weighted_zeros_zeta_le
#print axioms ATK.Round17.weighted_jensen_y

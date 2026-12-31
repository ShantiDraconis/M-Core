import ATK.BurnolSpectralRemainder20261231
import Mathlib.NumberTheory.LSeries.RiemannZeta
open Filter Topology Complex MeasureTheory
namespace ATK.BurnolZetaPhase
noncomputable def phase (s : ℂ) : ℂ :=
  (s / (1 - s))^3 * (Gammaℝ s / Gammaℝ (1-s))
noncomputable def onLine (γ y : ℝ) : ℂ := phase (1/2 + ((γ+y : ℝ) : ℂ)*I)

theorem phase_unit (s : ℂ) (hs : s.re = 1/2) : ‖phase s‖ = 1 := by
  have hre : 0 < s.re := by rw [hs]; norm_num
  have h₁ : 1-s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [hs]; norm_num
    · simp
  have hn : s ≠ 0 := by intro h; simp [h] at hre
  have hG := Gammaℝ_ne_zero_of_re_pos hre
  unfold phase
  rw [h₁, norm_mul, norm_pow, norm_div, norm_div, norm_conj, Gammaℝ_conj, norm_conj,
      div_self (norm_ne_zero_iff.mpr hn), div_self (norm_ne_zero_iff.mpr hG)]
  norm_num

theorem phase_transport (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    phase s * riemannZeta s = (s/(1-s))^3 * riemannZeta (1-s) := by
  have hn : s ≠ 0 := by intro h; simp [h] at hs0
  have hn' : 1-s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hG := Gammaℝ_ne_zero_of_re_pos hs0
  have hG' : Gammaℝ (1-s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [riemannZeta_def_of_ne_zero hn, riemannZeta_def_of_ne_zero hn',
    completedRiemannZeta_one_sub]
  unfold phase
  field_simp

theorem phase_diff (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    DifferentiableAt ℂ phase s := by
  have hn : 1-s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hG := Gammaℝ_ne_zero_of_re_pos hs0
  have hG' : Gammaℝ (1-s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have dG (z : ℂ) (hz : Gammaℝ z ≠ 0) : DifferentiableAt ℂ Gammaℝ z := by
    have h := differentiable_Gammaℝ_inv.differentiableAt (x := z)
    have h' := h.inv (inv_ne_zero hz)
    have heq : (fun s : ℂ => (Gammaℝ s)⁻¹)⁻¹ = Gammaℝ := by
      funext x
      simp
    rwa [heq] at h'
  unfold phase
  apply DifferentiableAt.mul
  · apply DifferentiableAt.pow
    exact differentiableAt_id.div (by fun_prop) hn
  · exact (dG s hG).div ((dG (1-s) hG').comp s
      (by fun_prop)) hG'

theorem onLine_diff (γ y : ℝ) : DifferentiableAt ℝ (onLine γ) y := by
  unfold onLine
  have hr : (1/2 + ((γ+y : ℝ) : ℂ)*I).re = 1/2 := by simp
  have h := phase_diff _ (by rw [hr]; norm_num) (by rw [hr]; norm_num)
  have hg : DifferentiableAt ℝ (fun z : ℝ => (1/2 : ℂ) + ((γ+z : ℝ) : ℂ)*I) y := by fun_prop
  exact (h.restrictScalars ℝ).comp y hg

theorem onLine_unit (γ y : ℝ) : ‖onLine γ y‖ = 1 := by
  apply phase_unit
  simp

theorem onLine_lipschitz_from_origin (γ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y, |y| ≤ 1 → ‖onLine γ y - onLine γ 0‖ ≤ L*|y| := by
  obtain ⟨C, hC, hbig⟩ := (onLine_diff γ 0).isBigO_sub.exists_pos
  have hnear : ∀ᶠ y : ℝ in 𝓝 0, ‖onLine γ y - onLine γ 0‖ ≤ C*|y| := by
    simpa [Real.norm_eq_abs] using hbig.bound
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨max C (2/r), le_trans hC.le (le_max_left _ _), ?_⟩
  intro y _
  by_cases hy : |y| < r
  · exact (h (by simpa [Real.dist_eq] using hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · have hny : r ≤ |y| := le_of_not_gt hy
    have hn : ‖onLine γ y - onLine γ 0‖ ≤ 2 := by
      calc
        _ ≤ ‖onLine γ y‖ + ‖onLine γ 0‖ := norm_sub_le _ _
        _ = 2 := by rw [onLine_unit, onLine_unit]; norm_num
    have htwo : 2 ≤ (2/r)*|y| := by
      calc
        2 = (2/r)*r := by field_simp
        _ ≤ (2/r)*|y| := mul_le_mul_of_nonneg_left hny (by positivity)
    exact hn.trans (htwo.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (abs_nonneg _)))

/-- Genuine analytic phase of the zeta functional equation, at any height, has
an exact L² pole-subtracted limit, without a hypothesis on the zeta zeros. -/
theorem zeta_phase_remainder_limit (γ : ℝ) (e : ℕ → ℝ)
    (hepos : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) :
    let V := onLine γ
    Tendsto (fun n => ∫ y : ℝ,
      ‖ATK.BurnolSpectralRemainder.quotient V (e n) y -
        ATK.BurnolSpectralRemainder.quotient V 0 y‖^2) atTop (𝓝 0) := by
  obtain ⟨L, hL, hLip⟩ := onLine_lipschitz_from_origin γ
  have hm : Measurable (onLine γ) :=
    (show Differentiable ℝ (onLine γ) from onLine_diff γ).continuous.measurable
  exact ATK.BurnolSpectralRemainder.remainder_l2_convergence _ L hL
    (fun y => (onLine_unit γ y).le) hLip hm e hepos he

end ATK.BurnolZetaPhase
#print axioms ATK.BurnolZetaPhase.phase_unit
#print axioms ATK.BurnolZetaPhase.phase_transport
#print axioms ATK.BurnolZetaPhase.phase_diff
#print axioms ATK.BurnolZetaPhase.onLine_lipschitz_from_origin
#print axioms ATK.BurnolZetaPhase.zeta_phase_remainder_limit

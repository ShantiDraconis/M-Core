import ATK.RHHankelGeral20270102

-- Serve a: rh (cota de Gabcke, tijolo 4b-ii). Derivada do círculo de Hankel num anel.

/-! # Círculo de Hankel num anel `r < |z| < ρ`

Mesma derivada em `δ` do tijolo 4a (#541), com `F` holomorfa só no anel. Serve para `1/(z − a)` com `δ > |a|`.
-/

namespace ATK.RHHankelAnel
open Complex Set Filter Topology MeasureTheory intervalIntegral Metric
open ATK.RHHankel (pt lift norm_pt norm_lift contAt_lift cont_φ)
open ATK.RHHankelGeral (u dδ dφ K g J)

def Ann (r ρ : ℝ) : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < ρ}

theorem isOpen_Ann (r ρ : ℝ) : IsOpen (Ann r ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem ptA_mem {r ρ δ : ℝ} (h0 : r < δ) (h2 : δ < ρ) (φ : ℝ) (hr : 0 ≤ r := by positivity) : pt δ φ ∈ Ann r ρ := by
  refine ⟨?_, ?_⟩ <;> rw [norm_pt δ φ (hr.trans h0.le)] <;> assumption

variable {F : ℂ → ℂ}

variable {r ρ : ℝ} (hr : 0 ≤ r) (hF : DifferentiableOn ℂ F (Ann r ρ))
include hr hF

theorem hasDerivAt_F {z : ℂ} (hz : z ∈ Ann r ρ) : HasDerivAt F (deriv F z) z :=
  (hF.differentiableAt ((isOpen_Ann r ρ).mem_nhds hz)).hasDerivAt

theorem hasDerivAt_u_δ (s : ℂ) {δ : ℝ} (h0 : r < δ) (h2 : δ < ρ) (φ : ℝ) :
    HasDerivAt (fun d => u F s d φ) (dδ F s δ φ) δ := by
  have hlog : HasDerivAt (fun d : ℝ => ((Real.log d : ℝ) : ℂ)) ((δ⁻¹ : ℝ) : ℂ) δ :=
    (Real.hasDerivAt_log (hr.trans_lt h0).ne').ofReal_comp
  have hin : HasDerivAt (fun d : ℝ => s * ((Real.log d : ℂ) + φ * I)) (s * ((δ⁻¹ : ℝ) : ℂ)) δ := by
    simpa using (hlog.add_const ((φ : ℂ) * I)).const_mul s
  have hl : HasDerivAt (fun d => lift s d φ) (lift s δ φ * (s * ((δ⁻¹ : ℝ) : ℂ))) δ := by
    simpa [ATK.RHHankel.lift] using hin.cexp
  have hp : HasDerivAt (fun d : ℝ => pt d φ) (cexp (φ * I)) δ := by
    simpa [ATK.RHHankel.pt] using (hasDerivAt_id δ).ofReal_comp.mul_const (cexp (φ * I))
  have hfc : HasDerivAt (fun d : ℝ => F (pt d φ)) (deriv F (pt δ φ) * cexp (φ * I)) δ :=
    HasDerivAt.comp (h := fun d : ℝ => pt d φ) δ (hasDerivAt_F hr hF (ptA_mem h0 h2 φ hr)) hp
  exact (hl.mul hfc).congr_deriv (by unfold dδ; push_cast; ring)

theorem hasDerivAt_u_φ (s : ℂ) {δ : ℝ} (h0 : r < δ) (h2 : δ < ρ) (φ : ℝ) :
    HasDerivAt (fun p => u F s δ p) (dφ F s δ φ) φ := by
  have hin : HasDerivAt (fun p : ℝ => s * ((Real.log δ : ℂ) + p * I)) (s * I) φ := by
    have := ((hasDerivAt_id φ).ofReal_comp.mul_const I).const_add (Real.log δ : ℂ)
    simpa using this.const_mul s
  have hl : HasDerivAt (fun p => lift s δ p) (lift s δ φ * (s * I)) φ := by
    simpa [ATK.RHHankel.lift] using hin.cexp
  have he : HasDerivAt (fun p : ℝ => cexp (p * I)) (cexp (φ * I) * I) φ := by
    simpa using ((hasDerivAt_id φ).ofReal_comp.mul_const I).cexp
  have hp : HasDerivAt (fun p : ℝ => pt δ p) (δ * (cexp (φ * I) * I)) φ := by
    simpa [ATK.RHHankel.pt] using he.const_mul (δ : ℂ)
  have hfc : HasDerivAt (fun p : ℝ => F (pt δ p)) (deriv F (pt δ φ) * (δ * (cexp (φ * I) * I))) φ :=
    HasDerivAt.comp (h := fun p : ℝ => pt δ p) φ (hasDerivAt_F hr hF (ptA_mem h0 h2 φ hr)) hp
  exact (hl.mul hfc).congr_deriv (by unfold dφ; ring)

theorem contAt_F_pt {d φ : ℝ} (h0 : r < d) (h2 : d < ρ) :
    ContinuousAt (fun p : ℝ × ℝ => F (pt p.1 p.2)) (d, φ) := by
  have hc : ContinuousAt F (pt d φ) := (hasDerivAt_F hr hF (ptA_mem h0 h2 φ hr)).continuousAt
  have hp : ContinuousAt (fun p : ℝ × ℝ => pt p.1 p.2) (d, φ) := by unfold ATK.RHHankel.pt; fun_prop
  exact ContinuousAt.comp (g := F) (f := fun p : ℝ × ℝ => pt p.1 p.2) hc hp

theorem contAt_F'_pt {d φ : ℝ} (h0 : r < d) (h2 : d < ρ) :
    ContinuousAt (fun p : ℝ × ℝ => deriv F (pt p.1 p.2)) (d, φ) := by
  have hd := hF.deriv (isOpen_Ann r ρ)
  have hc : ContinuousAt (deriv F) (pt d φ) :=
    (hd.differentiableAt ((isOpen_Ann r ρ).mem_nhds (ptA_mem h0 h2 φ hr))).continuousAt
  have hp : ContinuousAt (fun p : ℝ × ℝ => pt p.1 p.2) (d, φ) := by unfold ATK.RHHankel.pt; fun_prop
  exact ContinuousAt.comp (g := deriv F) (f := fun p : ℝ × ℝ => pt p.1 p.2) hc hp

theorem contAt_dδ (s : ℂ) {d φ : ℝ} (h0 : r < d) (h2 : d < ρ) :
    ContinuousAt (fun p : ℝ × ℝ => dδ F s p.1 p.2) (d, φ) := by
  have h1 := contAt_lift s (φ := φ) (hr.trans_lt h0)
  have h3 := contAt_F_pt hr hF (φ := φ) h0 h2
  have h4 := contAt_F'_pt hr hF (φ := φ) h0 h2
  have hdiv : ContinuousAt (fun p : ℝ × ℝ => s / (p.1 : ℂ)) (d, φ) := by
    refine continuousAt_const.div (by fun_prop) ?_
    exact_mod_cast (hr.trans_lt h0).ne'
  unfold dδ
  exact ((h1.mul hdiv).mul h3).add (h1.mul (h4.mul (by fun_prop)))

theorem contAt_dφ (s : ℂ) {d φ : ℝ} (h0 : r < d) (h2 : d < ρ) :
    ContinuousAt (fun p : ℝ × ℝ => dφ F s p.1 p.2) (d, φ) := by
  have h1 := contAt_lift s (φ := φ) (hr.trans_lt h0)
  have h3 := contAt_F_pt hr hF (φ := φ) h0 h2
  have h4 := contAt_F'_pt hr hF (φ := φ) h0 h2
  unfold dφ
  exact ((h1.mul continuousAt_const).mul h3).add (h1.mul (h4.mul (by fun_prop)))

theorem contAt_u (s : ℂ) {d φ : ℝ} (h0 : r < d) (h2 : d < ρ) :
    ContinuousAt (fun p : ℝ × ℝ => u F s p.1 p.2) (d, φ) :=
  (contAt_lift s (hr.trans_lt h0)).mul (contAt_F_pt hr hF h0 h2)

theorem deriv_K (s : ℂ) {δ : ℝ} (h0 : r < δ) (h2 : δ < ρ) :
    HasDerivAt (K F s) ((cexp (2 * Real.pi * I * s) - 1) * ((δ : ℂ) ^ (s - 1) * F δ)) δ := by
  have hδ0 : 0 < δ := hr.trans_lt h0
  set ε := min (δ - r) (ρ - δ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; have := lt_min (sub_pos.mpr h0) (sub_pos.mpr h2); linarith
  have hεδ : ε < δ - r := by rw [hε]; have := min_le_left (δ - r) (ρ - δ); linarith
  have hε2 : δ + ε < ρ := by rw [hε]; have := min_le_right (δ - r) (ρ - δ); linarith
  set S : Set ℝ := Icc (δ - ε) (δ + ε) with hS
  have hSn : S ∈ 𝓝 δ := Icc_mem_nhds (by linarith) (by linarith)
  have hSin : ∀ d ∈ S, r < d ∧ d < ρ := fun d hd => ⟨by linarith [hd.1], by linarith [hd.2]⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => dδ F s p.1 p.2)
    (fun p hp => (contAt_dδ hr hF s (hSin p.1 hp.1).1 (hSin p.1 hp.1).2).continuousWithinAt)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 2 * Real.pi)
    (F := fun d φ => u F s d φ) (F' := fun d φ => dδ F s d φ) (x₀ := δ) (bound := fun _ => B) hSn
    (Filter.eventually_of_mem hSn fun d hd =>
      (cont_φ fun φ => contAt_u hr hF s (hSin d hd).1 (hSin d hd).2).aestronglyMeasurable)
    ((cont_φ fun φ => contAt_u hr hF s h0 h2).intervalIntegrable _ _)
    ((cont_φ fun φ => contAt_dδ hr hF s h0 h2).aestronglyMeasurable)
    (Eventually.of_forall fun φ hφ d hd => by
      have hφ' : φ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        rw [uIoc_of_le (by positivity)] at hφ; exact Ioc_subset_Icc_self hφ
      exact hB (d, φ) ⟨hd, hφ'⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun φ _ d hd => hasDerivAt_u_δ hr hF s (hSin d hd).1 (hSin d hd).2 φ)
  have hd := hmain.2.const_mul I
  refine hd.congr_deriv ?_
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ0.ne'
  have hrel : ∀ φ, dδ F s δ φ = (I * δ)⁻¹ * dφ F s δ φ := by
    intro φ; rw [ATK.RHHankelGeral.dφ_eq s hδ0 φ]; field_simp
  simp_rw [hrel, intervalIntegral.integral_const_mul]
  rw [integral_eq_sub_of_hasDerivAt (fun φ _ => hasDerivAt_u_φ hr hF s h0 h2 φ)
    ((cont_φ fun φ => contAt_dφ hr hF s h0 h2).intervalIntegrable _ _), ATK.RHHankelGeral.u_dois_pi, ATK.RHHankelGeral.u_zero]
  have hcp : (δ : ℂ) ^ (s - 1) = cexp (s * Real.log δ) * (δ : ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ hδc, Complex.cpow_one, Complex.cpow_def_of_ne_zero hδc,
      ← Complex.ofReal_log hδ0.le, div_eq_mul_inv, mul_comm (Complex.ofReal _ : ℂ) s]
  rw [hcp]; field_simp


end ATK.RHHankelAnel

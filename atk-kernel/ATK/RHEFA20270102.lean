import ATK.RHRemovivel20270102

-- Serve a: rh (cota de Gabcke, tijolo 4b-iv). Equação funcional aproximada com resto exato.

/-! # Equação funcional aproximada com resto exato

Para `N, M ∈ ℕ`, `2πM < δ < 2π(M+1)`, todo `s ≠ 1` com `Γ(1−s) ≠ 0`:
`ζ(s) = Σ_{n=1}^{N} n^{−s} + χ(s)·Σ_{k=1}^{M} k^{s−1} + Γ(1−s)·e^{−iπs}/(2πi)·H_N δ s`,
`χ(s) = 2(2π)^{s−1} sin(πs/2) Γ(1−s)`, `H_N δ s = K(F_N) s δ + (e^{2πis}−1)∫_δ^∞ x^{s−1}e^{−Nx}/(eˣ−1) dx`.
-/

namespace ATK.RHEFA
open Complex Set Filter Topology MeasureTheory intervalIntegral Metric
open ATK.RHHankel (pt lift norm_pt norm_lift contAt_lift cont_φ w)
open ATK.RHHankelGeral (u K g J)
open ATK.RHZetaResto (FN HN S)
open ATK.RHRemovivel (Pol PolS PolI β ρM)
open ATK.RHPolo (P R c)

theorem differentiable_K_cont {F : ℂ → ℂ} {δ : ℝ} (h0 : 0 < δ) (hc : ∀ φ : ℝ, ContinuousAt F (pt δ φ)) :
    Differentiable ℂ fun s => K F s δ := by
  intro s₀
  have hFp : Continuous fun φ : ℝ => F (pt δ φ) := by
    refine continuous_iff_continuousAt.mpr fun φ => ?_
    have hp : Continuous fun φ : ℝ => pt δ φ := by unfold ATK.RHHankel.pt; fun_prop
    exact ContinuousAt.comp (g := F) (f := fun φ => pt δ φ) (hc φ) hp.continuousAt
  have hu : ∀ z : ℂ, Continuous fun φ : ℝ => u F z δ φ := fun z => by
    have hl : Continuous fun φ : ℝ => ATK.RHHankel.lift z δ φ := by unfold ATK.RHHankel.lift; fun_prop
    exact hl.mul hFp
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨Bf, hBf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    (f := fun φ => F (pt δ φ))
    hFp.continuousOn
  set W := |Real.log δ| + 2 * Real.pi
  have hw : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖w δ φ‖ ≤ W := by
    intro φ hφ
    calc ‖w δ φ‖ ≤ ‖(Real.log δ : ℂ)‖ + ‖(φ : ℂ) * I‖ := norm_add_le _ _
      _ = |Real.log δ| + |φ| := by simp
      _ ≤ W := by rw [abs_of_nonneg hφ.1]; linarith [hφ.2]
  set R := ‖s₀‖ + 1
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 2 * Real.pi) (𝕜 := ℂ)
    (F := fun z φ => u F z δ φ) (F' := fun z φ => w δ φ * u F z δ φ) (x₀ := s₀)
    (bound := fun _ => W * Real.exp (R * W) * Bf) (ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun z => (hu z).aestronglyMeasurable)
    ((hu s₀).intervalIntegrable _ _)
    (by
      have hwc : Continuous fun φ : ℝ => w δ φ := by unfold w; fun_prop
      exact (hwc.mul (hu s₀)).aestronglyMeasurable)
    (Eventually.of_forall fun φ hφ z hz => by
      rw [uIoc_of_le hpi] at hφ
      have hφ' := Ioc_subset_Icc_self hφ
      have hz' : ‖z‖ ≤ R := by
        have := norm_le_norm_add_norm_sub' z s₀
        have h := mem_ball_iff_norm.mp hz
        linarith
      rw [norm_mul, u, norm_mul]
      have h1 := hw φ hφ'
      have h2' : ‖lift z δ φ‖ ≤ Real.exp (R * W) := by
        refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
        rw [norm_mul]
        exact mul_le_mul hz' h1 (norm_nonneg _) (by positivity)
      have h3 := hBf φ hφ'
      calc ‖w δ φ‖ * (‖lift z δ φ‖ * ‖F (pt δ φ)‖) ≤ W * (Real.exp (R * W) * Bf) := by
            have := (norm_nonneg _).trans h3
            gcongr
        _ = W * Real.exp (R * W) * Bf := by ring)
    intervalIntegrable_const
    (Eventually.of_forall fun φ _ z _ => ATK.RHHankelGeral.hasDerivAt_u_s (F := F) z δ φ)
  exact ((hmain.2.const_mul I).differentiableAt)





/-- `T_M(s) = Σ_{k=1}^{M} k^{s−1}`. -/
noncomputable def T (M : ℕ) (s : ℂ) : ℂ := ∑ j ∈ Finset.range M, ((j + 1 : ℕ) : ℂ) ^ (s - 1)

theorem β_inj : Function.Injective β := by
  intro j k h; unfold β at h
  have : (j : ℝ) = k := by have := Real.pi_pos; nlinarith
  exact_mod_cast this

theorem sum_pol (M : ℕ) (Φ : ℂ → ℂ) :
    ∑ b ∈ Pol M, Φ b = ∑ j ∈ Finset.range M, (Φ ((β j : ℂ) * I) + Φ (((-β j : ℝ) : ℂ) * I)) := by
  have hdis : Disjoint (PolS M) (PolI M) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hb'
    have := congrArg Complex.im hk
    simp at this
    linarith [ATK.RHRemovivel.β_pos j, ATK.RHRemovivel.β_pos k]
  rw [Pol, Finset.sum_union hdis, PolS, PolI, Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
  · intro j _ k _ h
    have := congrArg Complex.im h; simp at this
    exact β_inj (by linarith)
  · intro j _ k _ h
    have := congrArg Complex.im h; simp at this
    exact β_inj this

theorem β_cpow (j : ℕ) (s : ℂ) :
    ((β j : ℝ) : ℂ) ^ (s - 1) = ((2 * Real.pi : ℝ) : ℂ) ^ (s - 1) * ((j + 1 : ℕ) : ℂ) ^ (s - 1) := by
  rw [show ((β j : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * (((j + 1 : ℕ) : ℝ) : ℂ) by unfold β; push_cast; ring,
    Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  push_cast; ring

/-- `H_N` num raio grande, `1 < Re s < 2`. -/
theorem HN_grande {N M : ℕ} {s : ℂ} (h1 : 1 < s.re) (h2 : s.re < 2) {δ : ℝ} (hδ1 : 2 * Real.pi * M < δ)
    (hδ2 : δ < ρM M) :
    HN N δ s = c s * (Gamma s * (riemannZeta s - S N s)) +
      c s * ((2 * Real.pi : ℝ) : ℂ) ^ (s - 1) * (Gamma ((s - 1) / 2) * Gamma (1 - (s - 1) / 2)) * T M s := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (by have : (0:ℝ) ≤ M := M.cast_nonneg; positivity) hδ1
  have hd := ATK.RHRemovivel.decomp (N := N) h1 hδ1 hδ2
  have hsplit : ∫ x in Ioi (0 : ℝ), g (FN N) s x = J (FN N) s δ + ∫ x in Ioi δ, g (FN N) s x := by
    rw [← Ioc_union_Ioi_eq_Ioi hδ0.le]
    rw [setIntegral_union (Set.disjoint_left.mpr fun x hx hx' => by simp at hx hx'; linarith [hx.2])
      measurableSet_Ioi ((ATK.RHZetaResto.integrableOn_gN N h1).mono_set Ioc_subset_Ioi_self)
      ((ATK.RHZetaResto.integrableOn_gN N h1).mono_set (Ioi_subset_Ioi hδ0.le))]
    rw [J, intervalIntegral.integral_of_le hδ0.le]
  have hb : Gamma s * (riemannZeta s - S N s) = ∫ x in Ioi (0 : ℝ), g (FN N) s x := by
    rw [ATK.RHZetaResto.zeta_split N h1, S, add_sub_cancel_left, ATK.RHZetaResto.gamma_mul_cauda N h1]
  have hR : ∑ b ∈ Pol M, R b s δ =
      c s * ((2 * Real.pi : ℝ) : ℂ) ^ (s - 1) * (Gamma ((s - 1) / 2) * Gamma (1 - (s - 1) / 2)) * T M s := by
    rw [sum_pol M (fun b => R b s δ), T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjM : (j : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.mp hj
    have hβδ : β j < δ := by
      unfold β; nlinarith [Real.pi_pos]
    rw [ATK.RHPolo.R_par (ATK.RHRemovivel.β_pos j) h1 h2 hβδ, β_cpow]
    ring
  unfold HN
  rw [hb, hsplit, ← hR, ← hd]
  simp only [c]
  ring

/-- `c(s)·Γ((s−1)/2)Γ(1−(s−1)/2) = −4πi·e^{iπs}·sin(πs/2)` onde `sin(π(s−1)/2) ≠ 0`. -/
theorem c_gammas {s : ℂ} (hsin : Complex.sin (Real.pi * ((s - 1) / 2)) ≠ 0) :
    c s * (Gamma ((s - 1) / 2) * Gamma (1 - (s - 1) / 2)) =
      -(4 * Real.pi * I * cexp (Real.pi * I * s) * Complex.sin (Real.pi * s / 2)) := by
  rw [Complex.Gamma_mul_Gamma_one_sub, c]
  have hI2 : cexp (Real.pi / 2 * I) = I := by
    rw [Complex.exp_mul_I]
    have h1 : Complex.cos (Real.pi / 2) = 0 := by exact_mod_cast Complex.cos_pi_div_two
    have h2 : Complex.sin (Real.pi / 2) = 1 := by exact_mod_cast Complex.sin_pi_div_two
    rw [h1, h2]; ring
  set A := cexp (Real.pi * I * s / 2) with hA
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have e1 : cexp (2 * Real.pi * I * s) = A ^ 4 := by
    rw [hA, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : cexp (Real.pi * I * s) = A ^ 2 := by
    rw [hA, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : cexp (-(Real.pi * s / 2) * I) = A⁻¹ := by
    rw [hA, ← Complex.exp_neg]; congr 1; ring
  have e4 : cexp (Real.pi * s / 2 * I) = A := by rw [hA]; congr 1; ring
  have e5 : cexp (-(Real.pi * ((s - 1) / 2)) * I) = A⁻¹ * I := by
    rw [show -(Real.pi * ((s - 1) / 2)) * I = -(Real.pi * s / 2) * I + Real.pi / 2 * I by ring,
      Complex.exp_add, e3, hI2]
  have e6 : cexp (Real.pi * ((s - 1) / 2) * I) = A * I⁻¹ := by
    rw [show Real.pi * ((s - 1) / 2) * I = Real.pi * s / 2 * I - Real.pi / 2 * I by ring,
      Complex.exp_sub, e4, hI2, div_eq_mul_inv]
  have hsin' := hsin
  rw [Complex.sin, e5, e6] at hsin'
  rw [Complex.sin, Complex.sin, e5, e6, e1, e2, e3, e4]
  have hI : I ≠ 0 := I_ne_zero
  rw [mul_div_assoc', div_eq_iff hsin']
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring_nf
  rw [show I ^ 4 = 1 by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num]
  ring


theorem differentiable_T (M : ℕ) : Differentiable ℂ (T M) := by
  unfold T
  refine Differentiable.fun_sum fun j _ => ?_
  intro s
  have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact ((hasStrictDerivAt_const_cpow (Or.inl hne)).hasDerivAt.differentiableAt).comp s
    (differentiableAt_id.sub_const 1)

theorem differentiable_dois_pi_cpow : Differentiable ℂ fun s : ℂ => ((2 * Real.pi : ℝ) : ℂ) ^ (s - 1) := by
  intro s
  have hne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  exact ((hasStrictDerivAt_const_cpow (Or.inl hne)).hasDerivAt.differentiableAt).comp s
    (differentiableAt_id.sub_const 1)

theorem differentiable_HN_grande (N : ℕ) {M : ℕ} {δ : ℝ} (hδ1 : 2 * Real.pi * M < δ) (hδ2 : δ < ρM M) :
    Differentiable ℂ (HN N δ) := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (by have : (0:ℝ) ≤ M := M.cast_nonneg; positivity) hδ1
  unfold HN
  refine (differentiable_K_cont hδ0 fun φ =>
    (ATK.RHRemovivel.differentiableAt_FN (ATK.RHRemovivel.exp_pt_ne_one hδ1 hδ2 φ)).continuousAt).add ?_
  exact (by fun_prop : Differentiable ℂ fun s : ℂ => cexp (2 * Real.pi * I * s) - 1).mul
    (ATK.RHHankelGeral.differentiable_cauda hδ0 (ATK.RHZetaResto.Cf_nonneg hδ0)
      (fun x hx => ATK.RHZetaResto.contAt_FN_real N (by linarith)) (ATK.RHZetaResto.htail_FN N hδ0))

/-- Lado direito inteiro (fora de `s = 1`). -/
noncomputable def Dir (N M : ℕ) (s : ℂ) : ℂ :=
  2 * Real.pi * I * cexp (Real.pi * I * s) * (riemannZeta s - S N s) * (Gamma (1 - s))⁻¹ -
    4 * Real.pi * I * cexp (Real.pi * I * s) * Complex.sin (Real.pi * s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (s - 1) * T M s

theorem differentiableOn_Dir (N M : ℕ) : DifferentiableOn ℂ (Dir N M) {1}ᶜ := by
  intro s hs
  have hz : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs
  have hg : DifferentiableAt ℂ (fun s : ℂ => (Gamma (1 - s))⁻¹) s :=
    (differentiable_one_div_Gamma (1 - s)).comp s (by fun_prop)
  unfold Dir
  refine DifferentiableAt.differentiableWithinAt ?_
  refine ((((by fun_prop : DifferentiableAt ℂ (fun s : ℂ => 2 * Real.pi * I * cexp (Real.pi * I * s)) s).mul
    (hz.sub (ATK.RHZetaResto.differentiable_S N s))).mul hg)).sub ?_
  exact (((by fun_prop : DifferentiableAt ℂ (fun s : ℂ => 4 * Real.pi * I * cexp (Real.pi * I * s) *
    Complex.sin (Real.pi * s / 2)) s).mul (differentiable_dois_pi_cpow s)).mul (differentiable_T M s))

theorem HN_todo_s (N : ℕ) {M : ℕ} {δ : ℝ} (hδ1 : 2 * Real.pi * M < δ) (hδ2 : δ < ρM M) {s : ℂ} (hs : s ≠ 1) :
    HN N δ s = Dir N M s := by
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 1).isPreconnected
  have hHa : AnalyticOnNhd ℂ (HN N δ) {1}ᶜ :=
    ((differentiable_HN_grande N hδ1 hδ2).differentiableOn).analyticOnNhd isOpen_compl_singleton
  have hDa : AnalyticOnNhd ℂ (Dir N M) {1}ᶜ := (differentiableOn_Dir N M).analyticOnNhd isOpen_compl_singleton
  have hz0 : (3 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp; norm_num
  refine hHa.eqOn_of_preconnected_of_eventuallyEq hDa hU hz0 ?_ hs
  filter_upwards [ball_mem_nhds (3 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
  have hre : 5 / 4 < z.re ∧ z.re < 7 / 4 := by
    have h := mem_ball_iff_norm.mp hz
    have := abs_re_le_norm (z - 3 / 2)
    simp at this
    constructor <;> [linarith [(abs_lt.mp (lt_of_le_of_lt this h)).1]; linarith [(abs_lt.mp (lt_of_le_of_lt this h)).2]]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    have : z = k := by apply mul_left_cancel₀ hpi; rw [hk]; ring
    have hk' : z.re = k := by rw [this]; simp
    have h1 : (1 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 2 := by linarith
    have : (1 : ℤ) < k := by exact_mod_cast h1
    have : k < (2 : ℤ) := by exact_mod_cast h2
    omega
  have hsin2 : Complex.sin (Real.pi * ((z - 1) / 2)) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    have : z = 2 * k + 1 := by
      have := mul_left_cancel₀ hpi (show (Real.pi : ℂ) * ((z - 1) / 2) = Real.pi * k by rw [hk]; ring)
      linear_combination 2 * this
    have hk' : z.re = 2 * k + 1 := by rw [this]; simp
    have h1 : (0 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 1 := by linarith
    have : (0 : ℤ) < k := by exact_mod_cast h1
    have : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hG : Gamma (1 - z) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have : z.re = 1 + m := by
      have := congrArg Complex.re hm; simp at this; linarith
    have h1 : (m : ℝ) < 1 := by linarith
    have h2 : (0 : ℝ) < m := by linarith
    have : m < 1 := by exact_mod_cast h1
    have : 0 < m := by exact_mod_cast h2
    omega
  rw [HN_grande (by linarith) (by linarith) hδ1 hδ2, Dir]
  have hr : c z * Gamma z = 2 * Real.pi * I * cexp (Real.pi * I * z) * (Gamma (1 - z))⁻¹ :=
    ATK.RHHankel.reflexao hsin hG
  have hcg := c_gammas hsin2
  rw [show c z * (Gamma z * (riemannZeta z - S N z)) +
      c z * ((2 * Real.pi : ℝ) : ℂ) ^ (z - 1) * (Gamma ((z - 1) / 2) * Gamma (1 - (z - 1) / 2)) * T M z =
      (c z * Gamma z) * (riemannZeta z - S N z) +
      (c z * (Gamma ((z - 1) / 2) * Gamma (1 - (z - 1) / 2))) * ((2 * Real.pi : ℝ) : ℂ) ^ (z - 1) * T M z by ring,
    hr, hcg]
  ring

/-- `χ(s) = 2(2π)^{s−1} sin(πs/2) Γ(1−s)`. -/
noncomputable def χ (s : ℂ) : ℂ := 2 * ((2 * Real.pi : ℝ) : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2) * Gamma (1 - s)

/-- **Equação funcional aproximada com resto exato.** Para `N, M ∈ ℕ`, `2πM < δ < 2π(M+1)`, `s ≠ 1`,
`Γ(1−s) ≠ 0`: `ζ(s) = Σ_{n=1}^{N} n^{−s} + χ(s)·Σ_{k=1}^{M} k^{s−1} + Γ(1−s)·e^{−iπs}/(2πi)·H_N δ s`. -/
theorem efa (N M : ℕ) {δ : ℝ} (hδ1 : 2 * Real.pi * M < δ) (hδ2 : δ < ρM M) {s : ℂ} (hs : s ≠ 1)
    (hG : Gamma (1 - s) ≠ 0) :
    riemannZeta s = S N s + χ s * T M s + Gamma (1 - s) * cexp (-(Real.pi * I * s)) / (2 * Real.pi * I) * HN N δ s := by
  rw [HN_todo_s N hδ1 hδ2 hs, Dir, χ]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_pos.ne', I_ne_zero]
  have he : cexp (-(Real.pi * I * s)) * cexp (Real.pi * I * s) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [mul_sub]
  have h1 : Gamma (1 - s) * cexp (-(Real.pi * I * s)) / (2 * Real.pi * I) *
      (2 * Real.pi * I * cexp (Real.pi * I * s) * (riemannZeta s - S N s) * (Gamma (1 - s))⁻¹) =
      (cexp (-(Real.pi * I * s)) * cexp (Real.pi * I * s)) * (riemannZeta s - S N s) *
        (Gamma (1 - s) * (Gamma (1 - s))⁻¹) * ((2 * Real.pi * I) / (2 * Real.pi * I)) := by ring
  have h2 : Gamma (1 - s) * cexp (-(Real.pi * I * s)) / (2 * Real.pi * I) *
      (4 * Real.pi * I * cexp (Real.pi * I * s) * Complex.sin (Real.pi * s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (s - 1) *
        T M s) =
      (cexp (-(Real.pi * I * s)) * cexp (Real.pi * I * s)) *
        (2 * Complex.sin (Real.pi * s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (s - 1) * T M s * Gamma (1 - s)) *
        ((2 * Real.pi * I) / (2 * Real.pi * I)) := by ring
  rw [h1, h2, he, mul_inv_cancel₀ hG, div_self hpi]
  ring

end ATK.RHEFA

import ATK.RHHankelGeral20270102

-- Serve a: rh (cota de Gabcke, tijolo 4a). ζ(s) = Σ_{n≤N} n^{−s} + resto de Hankel exato, todo s ≠ 1.

/-! # Soma parcial de ζ com resto de Hankel exato

`F_N(z) = e^{−Nz}/(eᶻ − 1)`, `H_N δ s = K(F_N) s δ + (e^{2πis} − 1)∫_δ^∞ x^{s−1}F_N(x) dx` (`0 < δ < 2π`).
Para todo `s ≠ 1` com `Γ(1−s) ≠ 0`:
`ζ(s) = Σ_{n=1}^{N} n^{−s} + Γ(1−s)·e^{−iπs}/(2πi)·H_N δ s`.
É a primeira metade da equação funcional aproximada (a soma `Σ n^{−s}`), com resto exato.
-/

namespace ATK.RHZetaResto
open Complex Set Filter Topology MeasureTheory intervalIntegral Metric
open ATK.RHHankelGeral (Dom isOpen_Dom)

noncomputable def FN (N : ℕ) (z : ℂ) : ℂ := cexp (-(N : ℂ) * z) * ATK.RHHankel.f z

theorem exp_ne_one_Dom {z : ℂ} (hz : z ∈ Dom (2 * Real.pi)) : cexp z - 1 ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  have hn' := congrArg (‖·‖) hn
  simp only [norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hn'
  have h0 := hz.1; have h2 := hz.2
  rcases eq_or_ne n 0 with rfl | hne
  · simp at hn'; rw [hn'] at h0; simp at h0
  · have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    nlinarith [Real.pi_pos]

theorem diffOn_FN (N : ℕ) : DifferentiableOn ℂ (FN N) (Dom (2 * Real.pi)) := by
  intro z hz
  have hf := (ATK.RHHankel.hasDerivAt_f (exp_ne_one_Dom hz)).differentiableAt
  exact ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => cexp (-(N : ℂ) * z)) z).mul hf).differentiableWithinAt

theorem norm_exp_neg_real (N : ℕ) (x : ℝ) : ‖cexp (-(N : ℂ) * x)‖ = Real.exp (-(N * x)) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem norm_FN_real (N : ℕ) {x : ℝ} (hx : 0 < x) : ‖FN N x‖ ≤ x⁻¹ := by
  rw [FN, norm_mul, norm_exp_neg_real]
  have h1 : Real.exp (-(N * x)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc Real.exp (-(N * x)) * ‖ATK.RHHankel.f x‖ ≤ 1 * x⁻¹ :=
        mul_le_mul h1 (ATK.RHHankel.norm_f_real hx) (norm_nonneg _) zero_le_one
    _ = x⁻¹ := one_mul _

/-- Constante das cotas. -/
noncomputable def CN (N : ℕ) : ℝ := 2 * Real.exp (N / 2)

theorem one_le_CN (N : ℕ) : 1 ≤ CN N := by
  unfold CN; have := Real.one_le_exp (show (0:ℝ) ≤ N / 2 by positivity); linarith

theorem hreal_FN (N : ℕ) : ∀ x : ℝ, 0 < x → x < 2 * Real.pi → ‖FN N x‖ ≤ CN N / x := by
  intro x hx _
  calc ‖FN N x‖ ≤ x⁻¹ := norm_FN_real N hx
    _ = 1 / x := (one_div x).symm
    _ ≤ CN N / x := div_le_div_of_nonneg_right (one_le_CN N) hx.le

theorem hsmall_FN (N : ℕ) : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ 1 / 2 → ‖FN N z‖ ≤ CN N / ‖z‖ := by
  intro z hz hz2
  rw [FN, norm_mul]
  have he : ‖cexp (-(N : ℂ) * z)‖ ≤ Real.exp (N / 2) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, norm_neg, Complex.norm_natCast]
    nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hf := ATK.RHHankel.norm_f_pequeno (norm_pos_iff.mp hz) hz2
  calc ‖cexp (-(N : ℂ) * z)‖ * ‖ATK.RHHankel.f z‖ ≤ Real.exp (N / 2) * (2 / ‖z‖) :=
        mul_le_mul he hf (norm_nonneg _) (Real.exp_pos _).le
    _ = CN N / ‖z‖ := by unfold CN; ring

theorem contAt_FN_real (N : ℕ) {x : ℝ} (hx : 0 < x) : ContinuousAt (fun y : ℝ => FN N y) x := by
  have hne : cexp (x : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_exp]; exact_mod_cast (sub_pos.mpr (by linarith [Real.add_one_lt_exp hx.ne'] : (1:ℝ) < Real.exp x)).ne'
  have hf := (ATK.RHHankel.hasDerivAt_f hne).continuousAt
  have h1 : ContinuousAt (fun y : ℝ => ATK.RHHankel.f y) x :=
    ContinuousAt.comp (g := ATK.RHHankel.f) (f := fun y : ℝ => (y : ℂ)) hf Complex.continuous_ofReal.continuousAt
  unfold FN
  exact (by fun_prop : ContinuousAt (fun y : ℝ => cexp (-(N : ℂ) * y)) x).mul h1

theorem htail_FN (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ x : ℝ, δ ≤ x → ‖FN N x‖ ≤ (1 - Real.exp (-δ))⁻¹ * Real.exp (-x) := by
  intro x hx
  have hx0 : 0 < x := by linarith
  rw [FN, norm_mul, norm_exp_neg_real]
  have h1 : Real.exp (-(N * x)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc Real.exp (-(N * x)) * ‖ATK.RHHankel.f x‖ ≤ 1 * ((1 - Real.exp (-δ))⁻¹ * Real.exp (-x)) :=
        mul_le_mul h1 (ATK.RHHankel.norm_f_cauda hδ hx) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem Cf_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ (1 - Real.exp (-δ))⁻¹ := by
  have := Real.exp_lt_one_iff.mpr (show -δ < 0 by linarith); exact inv_nonneg.mpr (by linarith)

/-! ## Integral de Bose da cauda -/

theorem serie_N (N : ℕ) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasSum (fun m : ℕ => (x : ℂ) ^ (s - 1) * cexp (-(((m + N + 1 : ℕ) : ℝ) * x)))
      (ATK.RHHankelGeral.g (FN N) s x) := by
  have h := (ATK.RHIntegralBose.serie_geom hx s).mul_left (cexp (-(N : ℂ) * x))
  have hval : cexp (-(N : ℂ) * x) * ((x : ℂ) ^ (s - 1) / (Real.exp x - 1)) = ATK.RHHankelGeral.g (FN N) s x := by
    rw [ATK.RHHankelGeral.g, FN, ATK.RHHankel.f, Complex.ofReal_exp, div_eq_mul_inv]; ring
  rw [hval] at h
  refine h.congr_fun ?_
  intro m
  rw [show cexp (-(((m + N + 1 : ℕ) : ℝ) * x)) = cexp (-(N : ℂ) * x) * cexp (-(((m + 1 : ℕ) : ℝ) * x)) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

theorem gamma_mul_cauda (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Gamma s * ∑' m : ℕ, 1 / ((m + N + 1 : ℕ) : ℂ) ^ s = ∫ x in Ioi (0 : ℝ), ATK.RHHankelGeral.g (FN N) s x := by
  have hs0 : 0 < s.re := by linarith
  have hsum : Summable fun m : ℕ =>
      ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * cexp (-(((m + N + 1 : ℕ) : ℝ) * x))‖ := by
    have h0 : Summable fun n : ℕ =>
        ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * cexp (-(((n + 1 : ℕ) : ℝ) * x))‖ := by
      simp_rw [ATK.RHIntegralBose.integral_norma_termo hs0]
      refine Summable.mul_right _ ?_
      have := (Real.summable_one_div_nat_add_rpow 1 s.re).mpr hs
      refine this.congr fun n => ?_
      have h1 : (0 : ℝ) ≤ n + 1 := by positivity
      rw [abs_of_nonneg h1]; push_cast
      rw [Real.div_rpow zero_le_one h1, Real.one_rpow]
    have := (summable_nat_add_iff N).mpr h0
    refine this.congr fun m => ?_
    simp only [Nat.cast_add, Nat.cast_one]
  have hint : ∀ m : ℕ, Integrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-(((m + N + 1 : ℕ) : ℝ) * x)))
      (volume.restrict (Ioi 0)) := by
    intro m
    exact ATK.RHIntegralBose.integravel_termo hs0 (m + N)
  have key := integral_tsum_of_summable_integral_norm hint hsum
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => (serie_N N hx s).tsum_eq)] at key
  rw [← key, ← tsum_mul_left]
  congr 1; funext m
  have ht := ATK.RHIntegralBose.termo hs0 (m + N)
  rw [show ((m + N + 1 : ℕ) : ℝ) = ((m + N + 1 : ℕ) : ℝ) from rfl]
  have e : (m + N + 1 : ℕ) = (m + N) + 1 := rfl
  rw [e, ht, mul_comm]
  congr 1
  have harg : (((m + N + 1 : ℕ) : ℂ)).arg ≠ Real.pi := by
    rw [show (((m + N + 1 : ℕ) : ℂ)) = (((m + N + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  push_cast at harg ⊢
  rw [one_div, one_div, inv_cpow _ _ harg]

theorem zeta_split (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = (∑ n ∈ Finset.range N, 1 / ((n + 1 : ℕ) : ℂ) ^ s) +
      ∑' m : ℕ, 1 / ((m + N + 1 : ℕ) : ℂ) ^ s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hsum : Summable fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s := by
    have := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    simpa using this
  rw [← hsum.sum_add_tsum_nat_add N]
  congr 1
  · refine Finset.sum_congr rfl fun n _ => ?_; push_cast; ring_nf
  · congr 1; funext m; push_cast; ring_nf


/-! ## Representação e continuação -/

theorem integrableOn_gN (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (ATK.RHHankelGeral.g (FN N) s) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (ATK.RHHankelGeral.intInt_g (diffOn_FN N) (hreal_FN N) hs one_pos (by linarith [Real.two_le_pi]))
  · refine Integrable.mono' ((ATK.RHHankel.intOn_rpow_exp (s.re - 1) one_pos).const_mul (1 - Real.exp (-1))⁻¹) ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable (fun x hx => (ATK.RHHankelGeral.contAt_g_of s
        (by linarith [mem_Ioi.mp hx]) (contAt_FN_real N (by linarith [mem_Ioi.mp hx]))).continuousWithinAt)
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : 1 < x) => ?_)
      have hx0 : 0 < x := by linarith
      rw [ATK.RHHankelGeral.g, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
      calc x ^ (s - 1).re * ‖FN N x‖ ≤ x ^ (s - 1).re * ((1 - Real.exp (-1))⁻¹ * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left (htail_FN N one_pos x hx.le) (by positivity)
        _ = (1 - Real.exp (-1))⁻¹ * (x ^ (s.re - 1) * Real.exp (-x)) := by simp; ring

/-- Soma parcial `Σ_{n=1}^{N} n^{−s}`. -/
noncomputable def S (N : ℕ) (s : ℂ) : ℂ := ∑ n ∈ Finset.range N, 1 / ((n + 1 : ℕ) : ℂ) ^ s

theorem hankel_repr_N (N : ℕ) {s : ℂ} (hs : 1 < s.re) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) :
    ATK.RHHankelGeral.K (FN N) s δ + (cexp (2 * Real.pi * I * s) - 1) * ∫ x in Ioi δ, ATK.RHHankelGeral.g (FN N) s x =
      (cexp (2 * Real.pi * I * s) - 1) * (Gamma s * (riemannZeta s - S N s)) := by
  rw [ATK.RHHankelGeral.circulo_eq_salto (diffOn_FN N) (hreal_FN N) (by norm_num : (0:ℝ) < 1 / 2)
    (hsmall_FN N) hs h0 h2, ← mul_add]
  congr 1
  rw [zeta_split N hs, S, add_sub_cancel_left, gamma_mul_cauda N hs]
  have hsplit : ∫ x in Ioi (0 : ℝ), ATK.RHHankelGeral.g (FN N) s x =
      (∫ x in Ioc 0 δ, ATK.RHHankelGeral.g (FN N) s x) + ∫ x in Ioi δ, ATK.RHHankelGeral.g (FN N) s x := by
    rw [← Ioc_union_Ioi_eq_Ioi h0.le]
    exact setIntegral_union (Set.disjoint_left.mpr fun x hx hx' => by simp at hx hx'; linarith [hx.2])
      measurableSet_Ioi ((integrableOn_gN N hs).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_gN N hs).mono_set (Ioi_subset_Ioi h0.le))
  rw [hsplit, ATK.RHHankelGeral.J, intervalIntegral.integral_of_le h0.le]

noncomputable def HN (N : ℕ) (δ : ℝ) (s : ℂ) : ℂ :=
  ATK.RHHankelGeral.K (FN N) s δ + (cexp (2 * Real.pi * I * s) - 1) * ∫ x in Ioi δ, ATK.RHHankelGeral.g (FN N) s x

theorem differentiable_HN (N : ℕ) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) : Differentiable ℂ (HN N δ) := by
  unfold HN
  exact (ATK.RHHankelGeral.differentiable_K (diffOn_FN N) h0 h2).add
    ((by fun_prop : Differentiable ℂ fun s : ℂ => cexp (2 * Real.pi * I * s) - 1).mul
      (ATK.RHHankelGeral.differentiable_cauda h0 (Cf_nonneg h0)
        (fun x hx => contAt_FN_real N (by linarith)) (htail_FN N h0)))

theorem differentiable_S (N : ℕ) : Differentiable ℂ (S N) := by
  unfold S
  refine Differentiable.fun_sum fun n _ => ?_
  intro s
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hd : DifferentiableAt ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ s) s :=
    (hasStrictDerivAt_const_cpow (Or.inl hne)).hasDerivAt.differentiableAt
  have hnz : ((n + 1 : ℕ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hne h.1
  exact (differentiableAt_const _).div hd hnz

noncomputable def DirN (N : ℕ) (s : ℂ) : ℂ :=
  2 * Real.pi * I * cexp (Real.pi * I * s) * (riemannZeta s - S N s) * (Gamma (1 - s))⁻¹

theorem differentiableOn_DirN (N : ℕ) : DifferentiableOn ℂ (DirN N) {1}ᶜ := by
  intro s hs
  have hz : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs
  have hg : DifferentiableAt ℂ (fun s : ℂ => (Gamma (1 - s))⁻¹) s :=
    (differentiable_one_div_Gamma (1 - s)).comp s (by fun_prop)
  unfold DirN
  exact (((by fun_prop : DifferentiableAt ℂ (fun s : ℂ => 2 * Real.pi * I * cexp (Real.pi * I * s)) s).mul
    (hz.sub (differentiable_S N s))).mul hg).differentiableWithinAt

theorem hankel_N_todo_s (N : ℕ) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) {s : ℂ} (hs : s ≠ 1) :
    HN N δ s = DirN N s := by
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 1).isPreconnected
  have hHa : AnalyticOnNhd ℂ (HN N δ) {1}ᶜ :=
    ((differentiable_HN N h0 h2).differentiableOn).analyticOnNhd isOpen_compl_singleton
  have hDa : AnalyticOnNhd ℂ (DirN N) {1}ᶜ := (differentiableOn_DirN N).analyticOnNhd isOpen_compl_singleton
  have hz0 : (3 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp; norm_num
  refine hHa.eqOn_of_preconnected_of_eventuallyEq hDa hU hz0 ?_ hs
  filter_upwards [ball_mem_nhds (3 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
  have hre : 5 / 4 < z.re ∧ z.re < 7 / 4 := by
    have h := mem_ball_iff_norm.mp hz
    have := abs_re_le_norm (z - 3 / 2)
    simp at this
    constructor <;> [linarith [(abs_lt.mp (lt_of_le_of_lt this h)).1]; linarith [(abs_lt.mp (lt_of_le_of_lt this h)).2]]
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    have : z = k := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      apply mul_left_cancel₀ hpi; rw [hk]; ring
    have hk' : z.re = k := by rw [this]; simp
    have h1 : (1 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 2 := by linarith
    have : (1 : ℤ) < k := by exact_mod_cast h1
    have : k < (2 : ℤ) := by exact_mod_cast h2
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
  have h1 : 1 < z.re := by linarith
  unfold HN DirN
  rw [hankel_repr_N N h1 h0 h2, ← mul_assoc, ATK.RHHankel.reflexao hsin hG]; ring

/-- **Soma parcial com resto de Hankel exato.** Para `0 < δ < 2π`, todo `N`, `s ≠ 1`, `Γ(1−s) ≠ 0`:
`ζ(s) = Σ_{n=1}^{N} n^{−s} + Γ(1−s)·e^{−iπs}/(2πi)·H_N δ s`. -/
theorem zeta_soma_mais_resto (N : ℕ) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) {s : ℂ} (hs : s ≠ 1)
    (hG : Gamma (1 - s) ≠ 0) :
    riemannZeta s = S N s + Gamma (1 - s) * cexp (-(Real.pi * I * s)) / (2 * Real.pi * I) * HN N δ s := by
  rw [hankel_N_todo_s N h0 h2 hs, DirN]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_pos.ne', I_ne_zero]
  have he : cexp (-(Real.pi * I * s)) * cexp (Real.pi * I * s) = 1 := by
    rw [← Complex.exp_add]; simp
  have : Gamma (1 - s) * cexp (-(Real.pi * I * s)) / (2 * Real.pi * I) *
      (2 * Real.pi * I * cexp (Real.pi * I * s) * (riemannZeta s - S N s) * (Gamma (1 - s))⁻¹) =
      (cexp (-(Real.pi * I * s)) * cexp (Real.pi * I * s)) * (riemannZeta s - S N s) *
        (Gamma (1 - s) * (Gamma (1 - s))⁻¹) * ((2 * Real.pi * I) / (2 * Real.pi * I)) := by ring
  rw [this, he, mul_inv_cancel₀ hG, div_self hpi]; ring

end ATK.RHZetaResto

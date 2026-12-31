import ATK.ZeroClasses.CanonicoInteira
import ATK.ZeroClasses.JensenLocal
import ATK.N6Montagem
import ATK.DeBruijnNewman

open Complex Filter Topology Metric Set Polynomial ComplexConjugate

namespace ATK.N6Folha

open ATK.BaseRiemannXi ATK.ZeroClasses.Canonico ATK.ZeroClasses.CanonicoInteira

abbrev rZ (q : ZM) : ℂ := ((q.1 : ATK.ZetaSimetria.Z) : ℂ)

/-! ## 1. Ordem de `ξ` no conjugado -/

theorem deriv_conj_sym {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hs : ∀ z, g (conj z) = conj (g z))
    (z : ℂ) : deriv g (conj z) = conj (deriv g z) := by
  have h := ((hg z).hasDerivAt).conj_conj
  have e : (conj ∘ g ∘ conj) = g := by
    funext w
    simp [Function.comp, hs]
  rw [e] at h
  exact h.deriv

theorem iteratedDeriv_conj_sym {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hs : ∀ z, g (conj z) = conj (g z)) : ∀ k z, iteratedDeriv k g (conj z) = conj (iteratedDeriv k g z) := by
  intro k
  induction k with
  | zero => intro z; simpa using hs z
  | succ k ih =>
    intro z
    rw [iteratedDeriv_succ]
    have hc : ContDiff ℂ (((⊤ : ℕ∞) : WithTop ℕ∞)) g := hg.contDiff
    exact deriv_conj_sym (hc.differentiable_iteratedDeriv k
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) ih z

theorem ordem_xi_conj (z : ℂ) : analyticOrderAt riemannXi (conj z) = analyticOrderAt riemannXi z := by
  have ha : ∀ w, AnalyticAt ℂ riemannXi w := fun w => differentiable_riemannXi.analyticAt w
  have key : ∀ n : ℕ, analyticOrderAt riemannXi (conj z) = n ↔ analyticOrderAt riemannXi z = n := by
    intro n
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha _),
      analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha _)]
    simp only [iteratedDeriv_conj_sym differentiable_riemannXi riemannXi_conj, map_eq_zero, ne_eq]
  by_cases ht : analyticOrderAt riemannXi z = ⊤
  · by_contra hne
    rw [ht] at hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have := (key m).mp hm.symm
    rw [ht] at this
    exact ENat.top_ne_natCast m this
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ht
    rw [← hm]
    exact (key m).mpr hm.symm

/-! ## 2. As duas involuções de `ZM` -/

theorem mem_Z_cr {ρ : ℂ} (hρ : ρ ∈ ATK.ZetaSimetria.Z) : 1 - conj ρ ∈ ATK.ZetaSimetria.Z := by
  have hc : conj ρ ∈ ATK.ZetaSimetria.Z := by
    refine ⟨?_, by simpa using hρ.2.1, by simpa using hρ.2.2⟩
    rw [riemannZeta_conj, hρ.1, map_zero]
  exact ATK.ZetaSimetria.tensao_mem_Z hc

theorem ordem_cr {ρ : ℂ} (hρ : ρ ∈ ATK.ZetaSimetria.Z) :
    analyticOrderNatAt riemannZeta ρ = analyticOrderNatAt riemannZeta (1 - conj ρ) := by
  have h0 : 0 < ρ.re := hρ.2.1
  have h1 : ρ.re < 1 := hρ.2.2
  have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
  have hre' : 0 < (1 - conj ρ).re := by simp only [sub_re, one_re, conj_re]; linarith
  have hρ1' : 1 - conj ρ ≠ 1 := by
    intro h
    have : (1 - conj ρ).re = 1 := by rw [h, one_re]
    simp only [sub_re, one_re, conj_re] at this
    linarith
  unfold analyticOrderNatAt
  rw [ATK.ZeroClasses.Jensen.ordem_zeta_eq_xi h0 hρ1, ATK.ZeroClasses.Jensen.ordem_zeta_eq_xi hre' hρ1',
    ATK.ZeroClasses.JensenLocal.ordem_xi_reflexao, ordem_xi_conj]

theorem ordem_refl {ρ : ℂ} (hρ : ρ ∈ ATK.ZetaSimetria.Z) :
    analyticOrderNatAt riemannZeta ρ = analyticOrderNatAt riemannZeta (1 - ρ) :=
  (ATK.ZeroClasses.JensenLocal.ordemNat_zeta_reflexao hρ.2.1 hρ.2.2).symm

/-- `ρ ↦ 1 − ρ`, nas cópias. -/
noncomputable def refl (q : ZM) : ZM :=
  ⟨⟨1 - rZ q, ATK.ZetaSimetria.tensao_mem_Z q.1.2⟩, Fin.cast (ordem_refl q.1.2) q.2⟩

/-- `ρ ↦ 1 − ρ̄`, nas cópias. -/
noncomputable def cr (q : ZM) : ZM :=
  ⟨⟨1 - conj (rZ q), mem_Z_cr q.1.2⟩, Fin.cast (ordem_cr q.1.2) q.2⟩

theorem rZ_refl (q : ZM) : rZ (refl q) = 1 - rZ q := rfl
theorem rZ_cr (q : ZM) : rZ (cr q) = 1 - conj (rZ q) := rfl

theorem refl_refl (q : ZM) : refl (refl q) = q := by
  rcases q with ⟨⟨ρ, hρ⟩, j⟩
  have e : (1 : ℂ) - (1 - ρ) = ρ := sub_sub_cancel 1 ρ
  refine Sigma.ext (Subtype.ext e) ?_
  refine (Fin.heq_ext_iff ?_).mpr ?_
  · show analyticOrderNatAt riemannZeta (1 - (1 - ρ)) = analyticOrderNatAt riemannZeta ρ
    rw [e]
  · simp [refl]

theorem cr_cr (q : ZM) : cr (cr q) = q := by
  rcases q with ⟨⟨ρ, hρ⟩, j⟩
  have e : (1 : ℂ) - conj (1 - conj ρ) = ρ := by simp
  refine Sigma.ext (Subtype.ext e) ?_
  refine (Fin.heq_ext_iff ?_).mpr ?_
  · show analyticOrderNatAt riemannZeta (1 - conj (1 - conj ρ)) = analyticOrderNatAt riemannZeta ρ
    rw [e]
  · simp [cr]

theorem mem_simT {T : ℝ} {q : ZM} : q ∈ simT T ↔ |(rZ q).im| ≤ T := by
  classical
  unfold simT
  rw [Finset.mem_sigma, Finset.mem_subtype, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨q.1.2, h⟩, Finset.mem_univ _⟩⟩

theorem refl_mem {T : ℝ} {q : ZM} (h : q ∈ simT T) : refl q ∈ simT T := by
  rw [mem_simT] at h ⊢
  rw [rZ_refl, sub_im, one_im, zero_sub, abs_neg]
  exact h

theorem cr_mem {T : ℝ} {q : ZM} (h : q ∈ simT T) : cr q ∈ simT T := by
  rw [mem_simT] at h ⊢
  rw [rZ_cr, sub_im, one_im, conj_im, zero_sub, neg_neg]
  exact h

/-! ## 3. As raízes `γ = −i(ρ − ½)` -/

/-- O zero de `H₀ = gXi/2` correspondente a `ρ`: `ξ(½ + iγ) = 0`. -/
noncomputable def gam (q : ZM) : ℂ := -I * (rZ q - 1 / 2)

theorem gam_refl (q : ZM) : gam (refl q) = -gam q := by
  unfold gam; rw [rZ_refl]; ring

theorem gam_cr (q : ZM) : gam (cr q) = conj (gam q) := by
  unfold gam
  rw [rZ_cr]
  simp only [map_mul, map_neg, conj_I, map_sub, map_div₀, map_one, map_ofNat]
  ring

theorem xi_meio_ne : riemannXi (1 / 2) ≠ 0 := by
  obtain ⟨x, hx, hz⟩ := ATK.ZetaSimetria.zeta_meio_neg
  intro h
  have h' := (riemannXi_eq_zero_iff (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)
    (by norm_num : (1 / 2 : ℂ) ≠ 1)).mp h
  rw [hz] at h'
  have : x = 0 := by exact_mod_cast h'
  linarith

theorem rZ_ne_meio (q : ZM) : rZ q ≠ 1 / 2 := by
  intro h
  have hz := q.1.2.1
  have : riemannZeta (1 / 2) = 0 := by rw [← h]; exact hz
  obtain ⟨x, hx, hx'⟩ := ATK.ZetaSimetria.zeta_meio_neg
  rw [hx'] at this
  have : x = 0 := by exact_mod_cast this
  linarith

theorem gam_ne (q : ZM) : gam q ≠ 0 := by
  unfold gam
  refine mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (sub_ne_zero.mpr (rZ_ne_meio q))

theorem gam_im_sq (q : ZM) : (gam q).im ^ 2 ≤ 1 / 4 := by
  have h0 : 0 < (rZ q).re := q.1.2.2.1
  have h1 : (rZ q).re < 1 := q.1.2.2.2
  have e : (gam q).im = -((rZ q).re - 1 / 2) := by
    unfold gam; simp
  rw [e]
  nlinarith

theorem rZ_ne_zero (q : ZM) : rZ q ≠ 0 := by
  intro h
  have := q.1.2.2.1
  rw [show ((q.1 : ATK.ZetaSimetria.Z) : ℂ) = rZ q from rfl, h, zero_re] at this
  exact lt_irrefl 0 this

theorem summable_gam : Summable (fun q : ZM => 1 / ‖gam q‖ ^ 2) := by
  refine (summable_ZM.mul_left 4).of_norm_bounded_eventually ?_
  filter_upwards [eventualmente_longe (r := rZ) rZ_ne_zero summable_ZM one_pos] with q hq
  have hg : 0 < ‖gam q‖ := norm_pos_iff.mpr (gam_ne q)
  have hn : ‖gam q‖ = ‖rZ q - 1 / 2‖ := by
    unfold gam; rw [norm_mul, norm_neg, norm_I, one_mul]
  have hlow : ‖rZ q‖ / 2 ≤ ‖gam q‖ := by
    rw [hn]
    have := norm_sub_norm_le (rZ q) (1 / 2)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have hr : 0 < ‖rZ q‖ := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  show 1 / ‖gam q‖ ^ 2 ≤ 4 * (1 / ‖rZ q‖ ^ 2)
  rw [div_le_iff₀ (by positivity)]
  have : ‖rZ q‖ ^ 2 ≤ 4 * ‖gam q‖ ^ 2 := by nlinarith
  calc (1 : ℝ) = ‖rZ q‖ ^ 2 * (1 / ‖rZ q‖ ^ 2) := by field_simp
    _ ≤ 4 * ‖gam q‖ ^ 2 * (1 / ‖rZ q‖ ^ 2) := by gcongr
    _ = 4 * (1 / ‖rZ q‖ ^ 2) * ‖gam q‖ ^ 2 := by ring


/-! ## 4. Os polinômios `Q_T = ∏_{|Im ρ| ≤ T} (1 − z/γ)` -/

noncomputable def Q (T : ℝ) : ℂ[X] := ∏ q ∈ simT T, (C 1 - C (gam q)⁻¹ * X)

theorem eval_Q (T : ℝ) (z : ℂ) : (Q T).eval z = ∏ q ∈ simT T, (1 - z / gam q) := by
  unfold Q
  rw [eval_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp [div_eq_inv_mul]

theorem Q_ne (T : ℝ) : Q T ≠ 0 := by
  intro h
  have := eval_Q T 0
  rw [h, eval_zero] at this
  simp at this

theorem soma_inv_gam (T : ℝ) : ∑ q ∈ simT T, (gam q)⁻¹ = 0 := by
  have h : ∑ q ∈ simT T, (gam q)⁻¹ = ∑ q ∈ simT T, (gam (refl q))⁻¹ :=
    Finset.sum_nbij' refl refl (fun q hq => refl_mem hq) (fun q hq => refl_mem hq)
      (fun q _ => refl_refl q) (fun q _ => refl_refl q) (fun q _ => by rw [refl_refl])
  simp only [gam_refl, inv_neg, Finset.sum_neg_distrib] at h
  linear_combination h / 2

theorem eval_Q_E1 (T : ℝ) (z : ℂ) : (Q T).eval z = ∏ q ∈ simT T, E1 (z / gam q) := by
  rw [eval_Q]
  unfold E1
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  have : ∑ q ∈ simT T, z / gam q = z * ∑ q ∈ simT T, (gam q)⁻¹ := by
    rw [Finset.mul_sum]; rfl
  rw [this, soma_inv_gam, mul_zero, Complex.exp_zero, mul_one]

theorem eval_Q_neg (T : ℝ) (z : ℂ) : (Q T).eval (-z) = (Q T).eval z := by
  rw [eval_Q, eval_Q]
  refine Finset.prod_nbij' refl refl (fun q hq => refl_mem hq) (fun q hq => refl_mem hq)
    (fun q _ => refl_refl q) (fun q _ => refl_refl q) (fun q _ => ?_)
  rw [gam_refl, div_neg, neg_div]

theorem Q_map_conj (T : ℝ) : (Q T).map (starRingEnd ℂ) = Q T := by
  unfold Q
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, map_one, map_inv₀, Polynomial.map_one]
  refine Finset.prod_nbij' cr cr (fun q hq => cr_mem hq) (fun q hq => cr_mem hq)
    (fun q _ => cr_cr q) (fun q _ => cr_cr q) (fun q _ => ?_)
  rw [gam_cr]

theorem Q_lifts (T : ℝ) : Q T ∈ Polynomial.lifts (algebraMap ℝ ℂ) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  have h : conj ((Q T).coeff n) = (Q T).coeff n := by
    have := congrArg (fun p => p.coeff n) (Q_map_conj T)
    simpa [Polynomial.coeff_map] using this
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h
  exact ⟨r, hr.symm⟩

/-- O polinômio real cujo complexificado é `Q_T`. -/
noncomputable def P (T : ℝ) : ℝ[X] := Classical.choose ((Polynomial.mem_lifts _).mp (Q_lifts T))

theorem P_map (T : ℝ) : (P T).map (algebraMap ℝ ℂ) = Q T :=
  Classical.choose_spec ((Polynomial.mem_lifts _).mp (Q_lifts T))

theorem P_ne (T : ℝ) : P T ≠ 0 := by
  intro h
  have := P_map T
  rw [h, Polynomial.map_zero] at this
  exact Q_ne T this.symm

theorem raizes_P (T : ℝ) : ∀ r ∈ ((P T).map (algebraMap ℝ ℂ)).roots, r.im ^ 2 ≤ 1 / 4 := by
  intro r hr
  rw [P_map, Polynomial.mem_roots (Q_ne T), IsRoot, eval_Q, Finset.prod_eq_zero_iff] at hr
  obtain ⟨q, _, hq⟩ := hr
  have hg := gam_ne q
  have : r = gam q := by
    field_simp at hq
    linear_combination -hq
  rw [this]
  exact gam_im_sq q


/-! ## 5. Convergência uniforme `Q_T → F = ∏' E1(z/γ)` -/

/-- O produto canônico de gênero 1 nos zeros de `H₀`. -/
noncomputable def F (z : ℂ) : ℂ := ∏' q : ZM, E1 (z / gam q)

theorem tendsto_P_unif (z0 : ℂ) (r : ℝ) :
    TendstoUniformlyOn (fun N : ℕ => fun z => ((P N).map (algebraMap ℝ ℂ)).eval z) F atTop
      (closedBall z0 r) := by
  have hR : (0 : ℝ) < ‖z0‖ + |r| + 1 := by positivity
  have h := prodE_tendstoUniformlyOn (r := gam) gam_ne summable_gam hR
  have hT : Tendsto (fun N : ℕ => simT (N : ℝ)) atTop atTop :=
    simT_tendsto.comp tendsto_natCast_atTop_atTop
  have h2 : TendstoUniformlyOn (fun N : ℕ => fun z => ∏ i ∈ simT (N : ℝ), E1 (z / gam i)) F atTop
      (closedBall 0 (‖z0‖ + |r| + 1)) := fun u hu => hT.eventually (h u hu)
  refine (h2.mono ?_).congr ?_
  · intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall, dist_zero_right]
    have := norm_sub_norm_le z z0
    have := le_abs_self r
    linarith
  · exact Filter.Eventually.of_forall fun N z _ => by
      show (∏ i ∈ simT (N : ℝ), E1 (z / gam i)) = ((P N).map (algebraMap ℝ ℂ)).eval z
      rw [P_map, eval_Q_E1]

theorem tendsto_Q (z : ℂ) : Tendsto (fun T : ℝ => (Q T).eval z) atTop (𝓝 (F z)) := by
  have h := ((prodE_multipliable (r := gam) gam_ne summable_gam z).hasProd).comp simT_tendsto
  refine h.congr fun T => ?_
  simp only [Function.comp, eval_Q_E1]

theorem F_neg (z : ℂ) : F (-z) = F z := by
  have h := tendsto_Q (-z)
  simp only [eval_Q_neg] at h
  exact tendsto_nhds_unique h (tendsto_Q z)

/-! ## 6. A soma simétrica `a_T = Σ_{|Im ρ| ≤ T} 1/ρ` converge -/

noncomputable def a (T : ℝ) : ℂ := ∑ q ∈ simT T, (rZ q)⁻¹

noncomputable def gpar (q : ZM) : ℂ := (rZ q)⁻¹ + (1 - rZ q)⁻¹

theorem dois_a (T : ℝ) : 2 * a T = ∑ q ∈ simT T, gpar q := by
  have h : ∑ q ∈ simT T, (rZ q)⁻¹ = ∑ q ∈ simT T, (rZ (refl q))⁻¹ :=
    Finset.sum_nbij' refl refl (fun q hq => refl_mem hq) (fun q hq => refl_mem hq)
      (fun q _ => refl_refl q) (fun q _ => refl_refl q) (fun q _ => by rw [refl_refl])
  unfold a gpar
  rw [Finset.sum_add_distrib, two_mul]
  congr 1

theorem summable_gpar : Summable gpar := by
  refine (summable_ZM.mul_left 2).of_norm_bounded_eventually ?_
  filter_upwards [eventualmente_longe (r := rZ) rZ_ne_zero summable_ZM two_pos] with q hq
  have h0 := rZ_ne_zero q
  have h1 : (1 : ℂ) - rZ q ≠ 0 := rZ_ne_zero (refl q)
  have e : gpar q = 1 / (rZ q * (1 - rZ q)) := by
    unfold gpar; field_simp; ring
  have hlow : ‖rZ q‖ / 2 ≤ ‖1 - rZ q‖ := by
    have := norm_sub_norm_le (rZ q) 1
    rw [norm_sub_rev] at this
    simp only [norm_one] at this
    linarith
  have hr : 0 < ‖rZ q‖ := by linarith
  rw [e, norm_div, norm_one, norm_mul]
  show 1 / (‖rZ q‖ * ‖1 - rZ q‖) ≤ 2 * (1 / ‖rZ q‖ ^ 2)
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = 2 * (1 / ‖rZ q‖ ^ 2) * (‖rZ q‖ * (‖rZ q‖ / 2)) := by field_simp
    _ ≤ 2 * (1 / ‖rZ q‖ ^ 2) * (‖rZ q‖ * ‖1 - rZ q‖) := by gcongr

noncomputable def aInf : ℂ := (∑' q, gpar q) / 2

theorem tendsto_a : Tendsto a atTop (𝓝 aInf) := by
  have h := (summable_gpar.hasSum).comp simT_tendsto
  have h2 : Tendsto (fun T => (∑ q ∈ simT T, gpar q) / 2) atTop (𝓝 aInf) := h.div_const 2
  refine h2.congr fun T => ?_
  rw [← dois_a]
  ring

/-! ## 7. A relação finita entre os produtos em `z` e em `s = ½ + iz` -/

theorem prod_E1_exp (T : ℝ) (w : ℂ) :
    (∏ q ∈ simT T, E1 (w / rZ q)) * cexp (-w * a T) = ∏ q ∈ simT T, (1 - w / rZ q) := by
  unfold E1 a
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, mul_assoc, ← Complex.exp_add]
  have : ∑ q ∈ simT T, w / rZ q + -w * ∑ q ∈ simT T, (rZ q)⁻¹ = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun q _ => ?_
    ring
  rw [this, Complex.exp_zero, mul_one]

theorem fator (q : ZM) (z : ℂ) :
    (1 - z / gam q) * (1 - (1 / 2) / rZ q) = 1 - (1 / 2 + z * I) / rZ q := by
  have h0 := rZ_ne_zero q
  have h1 : rZ q - 1 / 2 ≠ 0 := sub_ne_zero.mpr (rZ_ne_meio q)
  unfold gam
  have e : z / (-I * (rZ q - 1 / 2)) = z * I / (rZ q - 1 / 2) := by
    rw [div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) h1) h1]
    ring_nf; rw [I_sq]; ring
  rw [e]
  have h2 : (1 : ℂ) - (1 / 2) / rZ q = (rZ q - 1 / 2) / rZ q := by field_simp
  rw [h2, sub_mul, one_mul, div_mul_div_comm, mul_comm (z * I) (rZ q - 1/2), mul_div_mul_left _ _ h1]
  field_simp
  ring

theorem relacao (T : ℝ) (z : ℂ) :
    (Q T).eval z * ((∏ q ∈ simT T, E1 ((1 / 2) / rZ q)) * cexp (-(1 / 2) * a T)) =
      (∏ q ∈ simT T, E1 ((1 / 2 + z * I) / rZ q)) * cexp (-(1 / 2 + z * I) * a T) := by
  rw [prod_E1_exp, prod_E1_exp, eval_Q, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ => fator q z

theorem tendsto_prod_E1 (w : ℂ) :
    Tendsto (fun T : ℝ => ∏ q ∈ simT T, E1 (w / rZ q)) atTop (𝓝 (Pcan w)) :=
  (canonico_converge w).hasProd.comp simT_tendsto

theorem relacao_lim (z : ℂ) :
    F z * (Pcan (1 / 2) * cexp (-(1 / 2) * aInf)) =
      Pcan (1 / 2 + z * I) * cexp (-(1 / 2 + z * I) * aInf) := by
  have hexp : ∀ w : ℂ, Tendsto (fun T => cexp (w * a T)) atTop (𝓝 (cexp (w * aInf))) := fun w =>
    (Complex.continuous_exp.tendsto _).comp (tendsto_a.const_mul w)
  have hL := (tendsto_Q z).mul ((tendsto_prod_E1 (1 / 2)).mul (hexp (-(1 / 2))))
  have hR := (tendsto_prod_E1 (1 / 2 + z * I)).mul (hexp (-(1 / 2 + z * I)))
  refine tendsto_nhds_unique hL (hR.congr fun T => ?_)
  exact (relacao T z).symm

/-! ## 8. Com a forma de Hadamard de `ξ`: `F = gXi/gXi(0)` -/

theorem gXi_zero_ne : ATK.XiTP.gXi 0 ≠ 0 := by
  unfold ATK.XiTP.gXi
  simpa using xi_meio_ne

theorem relacao_K {A B : ℂ} (hAB : ∀ s, riemannXi s = cexp (A + B * s) * Pcan s) (z : ℂ) :
    F z * ATK.XiTP.gXi 0 = ATK.XiTP.gXi z * cexp ((-((B + aInf) * I)) * z) := by
  have E := relacao_lim z
  unfold ATK.XiTP.gXi
  rw [zero_mul, add_zero, hAB (1 / 2), hAB (1 / 2 + z * I)]
  have hne : cexp (-(1 / 2 + z * I) * aInf) ≠ 0 := Complex.exp_ne_zero _
  have E' : Pcan (1 / 2 + z * I) =
      F z * Pcan (1 / 2) * cexp (-(1 / 2) * aInf - (-(1 / 2 + z * I) * aInf)) := by
    rw [Complex.exp_sub, mul_div_assoc', eq_div_iff hne, ← E]
    ring
  rw [E']
  have : cexp (A + B * (1 / 2)) = cexp (A + B * (1 / 2 + z * I)) *
      cexp (-(1 / 2) * aInf - (-(1 / 2 + z * I) * aInf)) * cexp ((-((B + aInf) * I)) * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [this]
  ring

theorem K_zero {A B : ℂ} (hAB : ∀ s, riemannXi s = cexp (A + B * s) * Pcan s) : B + aInf = 0 := by
  set c : ℂ := -((B + aInf) * I) with hc
  have hrel := relacao_K hAB
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ATK.XiTP.gXi z ≠ 0 :=
    (ATK.XiTP.gXi_differentiable.continuous.continuousAt).eventually_ne gXi_zero_ne
  have heq : (fun z => cexp (c * z)) =ᶠ[𝓝 (0 : ℂ)] (fun z => cexp ((-c) * z)) := by
    filter_upwards [hev] with z hz
    have h1 := hrel z
    have h2 := hrel (-z)
    rw [F_neg, ATK.XiTP.gXi_neg] at h2
    have h3 : ATK.XiTP.gXi z * cexp (c * z) = ATK.XiTP.gXi z * cexp ((-c) * z) := by
      have e1 : c * z = -((B + aInf) * I) * z := by rw [hc]
      have e2 : (-c) * z = -((B + aInf) * I) * -z := by rw [hc]; ring
      rw [e1, e2, ← h1, ← h2]
    exact mul_left_cancel₀ hz h3
  have hd1 : HasDerivAt (fun z => cexp (c * z)) (c) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul c).cexp
    simpa using this
  have hd2 : HasDerivAt (fun z => cexp ((-c) * z)) (-c) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul (-c)).cexp
    simpa using this
  have := heq.deriv_eq
  rw [hd1.deriv, hd2.deriv] at this
  have hc0 : c = 0 := by linear_combination this / 2
  rw [hc] at hc0
  have := mul_eq_zero.mp (neg_eq_zero.mp hc0)
  rcases this with h | h
  · exact h
  · exact absurd h I_ne_zero

theorem F_eq {A B : ℂ} (hAB : ∀ s, riemannXi s = cexp (A + B * s) * Pcan s) (z : ℂ) :
    F z = (2 / ATK.XiTP.gXi 0) * ATK.DBN.H 0 z := by
  have h := relacao_K hAB z
  rw [K_zero hAB, zero_mul, neg_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [ATK.DBN.H_zero]
  have := gXi_zero_ne
  field_simp
  linear_combination h

/-- **N6 a partir da forma de Hadamard de `ξ`**: `1/8 ∈ S` (escala ATK; `1/2` na escala padrão). -/
theorem S_nonempty_de_hadamard (hAB : ∃ A B : ℂ, ∀ s, riemannXi s = cexp (A + B * s) * Pcan s) :
    (1 / 8 : ℝ) ∈ ATK.DBN.S := by
  obtain ⟨A, B, hAB⟩ := hAB
  refine ATK.N6Montagem.S_nonempty_de_aproximantes (fun N => P N) (2 / ATK.XiTP.gXi 0)
    (div_ne_zero two_ne_zero gXi_zero_ne) (fun N => P_ne _) (fun N => raizes_P _) ?_
  intro z0 r
  have h := tendsto_P_unif z0 r
  refine h.congr_right ?_
  intro z _
  exact F_eq hAB z

end ATK.N6Folha

#print axioms ATK.N6Folha.raizes_P
#print axioms ATK.N6Folha.tendsto_P_unif
#print axioms ATK.N6Folha.F_eq
#print axioms ATK.N6Folha.S_nonempty_de_hadamard

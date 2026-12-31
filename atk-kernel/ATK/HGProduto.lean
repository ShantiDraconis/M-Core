import ATK.HGZeros

/-!
# Hadamard geral, parte 2: o produto canônico `P_f = ∏' E1(z/ρ)` tem as ordens de `f`

* `Pf_differentiable`, `Pf_zero` (`P_f(0) = 1`), `Pf_ne_zero` fora dos zeros;
* **`ordem_Pf_eq`**: `ord_z P_f = ord_z f` em todo ponto;
* **`posLog_Pf_le`**: `log⁺‖P_f(z)‖ ≤ 3‖z‖^{7/4}·S`, `S = Σ 1/|ρ|^{7/4}`.
-/

open Complex Set Filter Topology Metric
open scoped Real

namespace ATK.HG

open ATK.ZeroClasses.Canonico ATK.ZeroClasses.CanonicoInteira

variable {f : ℂ → ℂ}

/-- O produto canônico de gênero 1 nos zeros de `f`. -/
noncomputable def Pf (f : ℂ → ℂ) (z : ℂ) : ℂ := ∏' q : ZMf f, E1 (z / rf q)

theorem Pf_differentiable (h : Ordem32 f) : Differentiable ℂ (Pf f) :=
  prodE_differentiable (r := fun q : ZMf f => rf q) (rf_ne_zero h) (summable_sq h)

theorem Pf_zero : Pf f 0 = 1 := by
  unfold Pf E1
  simp

theorem Pf_ne_zero (h : Ordem32 f) {w : ℂ} (hw : w ∉ Zf f) : Pf f w ≠ 0 :=
  prodE_ne_zero (r := fun q : ZMf f => rf q) (rf_ne_zero h) (summable_sq h)
    (fun q hq => hw (hq ▸ q.1.2))

/-- As cópias `(ρ₀, j)`. -/
noncomputable def copias (ρ₀ : Zf f) : Finset (ZMf f) :=
  (Finset.univ : Finset (Fin (analyticOrderNatAt f (ρ₀ : ℂ)))).map ⟨Sigma.mk ρ₀, sigma_mk_injective⟩

theorem mem_copias {ρ₀ : Zf f} {q : ZMf f} (hq : rf q = ρ₀) : q ∈ copias ρ₀ := by
  obtain ⟨ρ, j⟩ := q
  have : ρ = ρ₀ := Subtype.ext hq
  subst this
  simp [copias]

noncomputable def Presto (ρ₀ : Zf f) (z : ℂ) : ℂ :=
  ∏' q : ↑((copias ρ₀ : Set (ZMf f))ᶜ), E1 (z / rf q.1)

theorem summable_resto (h : Ordem32 f) (ρ₀ : Zf f) :
    Summable (fun q : ↑((copias ρ₀ : Set (ZMf f))ᶜ) => 1 / ‖rf q.1‖ ^ 2) :=
  (summable_sq h).subtype _

theorem Presto_differentiable (h : Ordem32 f) (ρ₀ : Zf f) : Differentiable ℂ (Presto ρ₀) :=
  prodE_differentiable (r := fun q : ↑((copias ρ₀ : Set (ZMf f))ᶜ) => rf q.1)
    (fun q => rf_ne_zero h q.1) (summable_resto h ρ₀)

theorem Presto_ne_zero (h : Ordem32 f) (ρ₀ : Zf f) : Presto ρ₀ ρ₀ ≠ 0 :=
  prodE_ne_zero (r := fun q : ↑((copias ρ₀ : Set (ZMf f))ᶜ) => rf q.1)
    (fun q => rf_ne_zero h q.1) (summable_resto h ρ₀) (fun q hq => q.2 (mem_copias hq))

theorem Pf_fator (h : Ordem32 f) (ρ₀ : Zf f) (z : ℂ) :
    Pf f z = E1 (z / (ρ₀ : ℂ)) ^ analyticOrderNatAt f (ρ₀ : ℂ) * Presto ρ₀ z := by
  set F : ZMf f → ℂ := fun q => E1 (z / rf q) with hF
  have h1 : Multipliable (F ∘ (↑) : ↑(copias ρ₀ : Set (ZMf f)) → ℂ) := Multipliable.of_finite
  have h2 : Multipliable (F ∘ (↑) : ↑((copias ρ₀ : Set (ZMf f))ᶜ) → ℂ) :=
    prodE_multipliable (r := fun q : ↑((copias ρ₀ : Set (ZMf f))ᶜ) => rf q.1)
      (fun q => rf_ne_zero h q.1) (summable_resto h ρ₀) z
  have hsplit := h1.tprod_mul_tprod_compl h2
  have hfin : ∏' q : ↑(copias ρ₀ : Set (ZMf f)), F q =
      E1 (z / (ρ₀ : ℂ)) ^ analyticOrderNatAt f (ρ₀ : ℂ) := by
    rw [Finset.tprod_subtype' (copias ρ₀) F]
    unfold copias
    rw [Finset.prod_map]
    show ∏ _x : Fin (analyticOrderNatAt f (ρ₀ : ℂ)), E1 (z / (ρ₀ : ℂ)) = _
    simp
  unfold Pf Presto
  rw [← hsplit, hfin]

theorem ordem_Pf (h : Ordem32 f) (ρ₀ : Zf f) :
    analyticOrderAt (Pf f) (ρ₀ : ℂ) = (analyticOrderNatAt f (ρ₀ : ℂ) : ℕ∞) := by
  have hw : (ρ₀ : ℂ) ≠ 0 := by
    intro h0
    have h1 : f (ρ₀ : ℂ) = 0 := ρ₀.2
    rw [h0] at h1
    exact h.zero h1
  set m := analyticOrderNatAt f (ρ₀ : ℂ) with hm
  set G : ℂ → ℂ := fun z => (-cexp (z / (ρ₀ : ℂ)) / (ρ₀ : ℂ)) ^ m * Presto ρ₀ z with hG
  have hGd : Differentiable ℂ G := by
    have := Presto_differentiable h ρ₀
    simp only [hG]
    fun_prop (disch := exact hw)
  have hG0 : G (ρ₀ : ℂ) ≠ 0 := by
    simp only [hG]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hw))
      (Presto_ne_zero h ρ₀)
  refine ((Pf_differentiable h).analyticAt _).analyticOrderAt_eq_natCast.mpr
    ⟨G, hGd.analyticAt _, hG0, Eventually.of_forall fun z => ?_⟩
  rw [Pf_fator h ρ₀ z, E1_fator _ _ hw, mul_pow, smul_eq_mul, hG]
  ring

/-- **`ord_z P_f = ord_z f`** para todo `z`. -/
theorem ordem_Pf_eq (h : Ordem32 f) (z : ℂ) : analyticOrderAt (Pf f) z = analyticOrderAt f z := by
  by_cases hz : z ∈ Zf f
  · rw [ordem_Pf h ⟨z, hz⟩]
    exact Nat.cast_analyticOrderNatAt (ordem_ne_top h z)
  · rw [analyticOrderAt_eq_zero.mpr (Or.inr (Pf_ne_zero h hz)),
      analyticOrderAt_eq_zero.mpr (Or.inr hz)]

theorem ordem_Pf_ne_top (h : Ordem32 f) (z : ℂ) : analyticOrderAt (Pf f) z ≠ ⊤ := by
  rw [ordem_Pf_eq h]
  exact ordem_ne_top h z

/-! ## Cota `log⁺‖P_f‖ ≤ 3‖z‖^{7/4} S` -/

theorem norm_E1_le_p {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (z : ℂ) :
    ‖E1 z‖ ≤ Real.exp (3 * ‖z‖ ^ p) := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have h1 := E1_sub_one_le hz
    have h2 : ‖E1 z‖ ≤ 1 + 3 * ‖z‖ ^ 2 := by
      calc ‖E1 z‖ = ‖(E1 z - 1) + 1‖ := by ring_nf
        _ ≤ ‖E1 z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + 3 * ‖z‖ ^ 2 := by rw [norm_one]; linarith
    have h3 : ‖z‖ ^ 2 ≤ ‖z‖ ^ p := by
      rcases (norm_nonneg z).eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (by linarith)]
        simp
      · rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge h0 hz (by norm_num; linarith)
    calc ‖E1 z‖ ≤ 1 + 3 * ‖z‖ ^ 2 := h2
      _ ≤ Real.exp (3 * ‖z‖ ^ 2) := by linarith [Real.add_one_le_exp (3 * ‖z‖ ^ 2)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have e : ‖E1 z‖ = ‖1 - z‖ * Real.exp z.re := by
      unfold E1
      rw [norm_mul, Complex.norm_exp]
    have h1 : ‖1 - z‖ ≤ 1 + ‖z‖ := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ := by rw [norm_one]
    have h2 : 1 + ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
    have h3 : Real.exp z.re ≤ Real.exp ‖z‖ := Real.exp_le_exp.mpr (Complex.re_le_norm z)
    have h4 : ‖z‖ ≤ ‖z‖ ^ p := by
      conv_lhs => rw [← Real.rpow_one ‖z‖]
      exact Real.rpow_le_rpow_of_exponent_le hz.le hp1
    rw [e]
    calc ‖1 - z‖ * Real.exp z.re ≤ Real.exp ‖z‖ * Real.exp ‖z‖ :=
          mul_le_mul (h1.trans h2) h3 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (2 * ‖z‖) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- `S = Σ 1/|ρ|^{7/4}`. -/
noncomputable def S74 (f : ℂ → ℂ) : ℝ := ∑' q : ZMf f, 1 / ‖rf q‖ ^ (7 / 4 : ℝ)

theorem S74_nonneg : 0 ≤ S74 f := by
  unfold S74
  refine tsum_nonneg fun q => ?_
  have := Real.rpow_nonneg (norm_nonneg (rf q)) (7 / 4 : ℝ)
  positivity

theorem norm_Pf_le (h : Ordem32 f) (z : ℂ) :
    ‖Pf f z‖ ≤ Real.exp (3 * ‖z‖ ^ (7 / 4 : ℝ) * S74 f) := by
  have hp : Tendsto (fun F : Finset (ZMf f) => ∏ i ∈ F, E1 (z / rf i)) atTop (𝓝 (Pf f z)) :=
    (prodE_multipliable (r := fun q : ZMf f => rf q) (rf_ne_zero h) (summable_sq h) z).hasProd
  have hn := (continuous_norm.tendsto _).comp hp
  have h74 := summable_pot h (p := 7 / 4) (by norm_num)
  refine le_of_tendsto' hn fun F => ?_
  simp only [Function.comp_apply]
  rw [norm_prod]
  have e : ∀ i : ZMf f, 3 * ‖z / rf i‖ ^ (7 / 4 : ℝ) = 3 * ‖z‖ ^ (7 / 4 : ℝ) * (1 / ‖rf i‖ ^ (7 / 4 : ℝ)) := by
    intro i
    rw [norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
    ring
  calc ∏ i ∈ F, ‖E1 (z / rf i)‖ ≤ ∏ i ∈ F, Real.exp (3 * ‖z / rf i‖ ^ (7 / 4 : ℝ)) :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
          (fun i _ => norm_E1_le_p (by norm_num) (by norm_num) _)
    _ = Real.exp (∑ i ∈ F, 3 * ‖z / rf i‖ ^ (7 / 4 : ℝ)) := (Real.exp_sum F _).symm
    _ ≤ Real.exp (3 * ‖z‖ ^ (7 / 4 : ℝ) * S74 f) := by
        apply Real.exp_le_exp.mpr
        simp_rw [e]
        rw [← Finset.mul_sum]
        have h0 : 0 ≤ 3 * ‖z‖ ^ (7 / 4 : ℝ) := by
          have := Real.rpow_nonneg (norm_nonneg z) (7 / 4 : ℝ)
          positivity
        refine mul_le_mul_of_nonneg_left (h74.sum_le_tsum F (fun i _ => ?_)) h0
        have := Real.rpow_nonneg (norm_nonneg (rf i)) (7 / 4 : ℝ)
        positivity

theorem posLog_Pf_le (h : Ordem32 f) (z : ℂ) : log⁺ ‖Pf f z‖ ≤ 3 * ‖z‖ ^ (7 / 4 : ℝ) * S74 f := by
  have hb := norm_Pf_le h z
  have h0 : 0 ≤ 3 * ‖z‖ ^ (7 / 4 : ℝ) * S74 f := by
    have := Real.rpow_nonneg (norm_nonneg z) (7 / 4 : ℝ)
    have := S74_nonneg (f := f)
    positivity
  rw [Real.posLog_def]
  refine max_le h0 ?_
  beta_reduce
  rcases (norm_nonneg (Pf f z)).eq_or_lt with h1 | h1
  · rw [← h1, Real.log_zero]
    exact h0
  · calc Real.log ‖Pf f z‖ ≤ Real.log (Real.exp (3 * ‖z‖ ^ (7 / 4 : ℝ) * S74 f)) :=
          Real.log_le_log h1 hb
      _ = _ := Real.log_exp _

end ATK.HG

#print axioms ATK.HG.ordem_Pf_eq
#print axioms ATK.HG.posLog_Pf_le

import ATK.ContracaoDN
import ATK.NecessidadeRH
import ATK.ZerosTruncados

/-!
# A seta `D_N → 0` como cadeia demonstrativa

`D_N` é a distância de Nyman–Beurling/Báez-Duarte (`ATK.Conditional.Riemann.DN`); o kernel já tem
`RH ⟺ D_N → 0` (`ATK.NecessidadeRH.rh_iff_DN`).

**1. Alvos de potência são falsos.**
* `potencia_implica_rh`: `D_N ≤ C·N^{−δ}` (`δ > 0`) ⇒ RH.
* `potencia_refutada_de_piso`: com o piso de Burnol `D_N ≥ c/log(N+2)` (`PisoLog`), nenhuma cota
  `D_N ≤ C·N^{−δ}` vale. Sob `¬RH` (zero fora da linha) também não (`potencia_refutada_fora`).
  `PisoLog` é teorema publicado (Burnol), não formalizado: a refutação é condicional a ele.
* `energia_potencia_refutada`: com `D_N ≤ E_N/N`, a variante `E_N ≤ C·N^α`, `α < 1`, cai junto.

**2. O alvo correto.** `rh_iff_energia_o`: RH ⟺ existe `E` com `D_N ≤ E_N/N` e `E_N/N → 0`
(`E_N = o(N)`), compatível com `D_N ~ C/log N`.

**3. A forma produto.** `tendsto_zero_iff_soma_log`: para `d_N > 0`, `d_N → 0` ⟺
`Σ_{k<N} −log(d_{k+1}/d_k) → ∞`. Com o piso de Burnol essa soma cresce no máximo como
`log log N` (`ATK.LeisDeGanho.soma_eta_le_loglog`): o ganho por passo é da ordem `1/(k log k)`.

**4. Rota de Möbius (etapas aritméticas).**
* `moebius_floor`: `Σ_{1≤k≤m} μ(k)·⌊m/k⌋ = 1`.
* `hasSum_telescopica`: `Σ_{m≥N} 1/(m(m+1)) = 1/N`.
* `integral_inv_sq`: `∫_m^{m+1} y^{−2} dy = 1/(m(m+1))`.
* `uniforme_refutada`: se `D_N ≤ Σ_{m≥N} B_N(m)²/(m(m+1))` e `|B_N(m)| ≤ C·N^{1/2−ε}`
  uniformemente, então `D_N ≤ C²·N^{−2ε}`; com `PisoLog` isso é impossível. O alvo certo é a
  média ponderada `Σ_{m≥N} B_N(m)²/(m(m+1)) → 0`, sem cota uniforme por potência.
-/

open Filter Topology Real ArithmeticFunction Finset

namespace ATK.SetaDN

open ATK.Conditional.Riemann

/-- Decaimento por potência de `D_N`. -/
def DecaiPotencia : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ N : ℕ, 1 ≤ N → DN N ≤ C * (N : ℝ) ^ (-δ)

theorem tendsto_de_potencia (h : DecaiPotencia) : Tendsto DN atTop (𝓝 0) := by
  obtain ⟨C, δ, hδ, hle⟩ := h
  have hlim : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop |>.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall DN_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN using hle N hN

theorem potencia_implica_rh (h : DecaiPotencia) : RiemannHypothesis :=
  ATK.BaezDuarteBridge.baezDuarteCriterion (tendsto_de_potencia h)

/-- `c/log(N+2) ≤ C·N^{−δ}` não vale para todo `N` grande. -/
theorem log_vence_potencia {c C δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (N₁ : ℕ) :
    ∃ N : ℕ, N₁ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ (-δ) < c / Real.log ((N : ℝ) + 2) := by
  -- log(x+2) = o(x^δ)
  have ho : (fun x : ℝ => Real.log (x + 2)) =o[atTop] fun x => x ^ δ := by
    have h1 := isLittleO_log_rpow_atTop hδ
    have h2 : (fun x : ℝ => Real.log (x + 2)) =O[atTop] fun x => Real.log x := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
        abs_of_nonneg (Real.log_nonneg (by linarith))]
      calc Real.log (x + 2) ≤ Real.log (x * x) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log x := by rw [Real.log_mul hx0.ne' hx0.ne']; ring
    exact h2.trans_isLittleO h1
  have hev := (ho.bound (show 0 < c / (|C| + 1) by positivity))
  have hev' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev
  obtain ⟨N₂, hN₂⟩ := (hev'.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (3 : ℝ)))).exists_forall_of_atTop
  refine ⟨max N₁ N₂, le_max_left _ _, ?_, ?_⟩
  · have h3 := (hN₂ (max N₁ N₂) (le_max_right _ _)).2
    have h1 : (1 : ℝ) ≤ ((max N₁ N₂ : ℕ) : ℝ) := by linarith
    exact_mod_cast h1
  · obtain ⟨hb, h3⟩ := hN₂ (max N₁ N₂) (le_max_right _ _)
    set x : ℝ := ((max N₁ N₂ : ℕ) : ℝ)
    have hx0 : 0 < x := by linarith
    have hl : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
    have hp : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl, abs_of_pos hp] at hb
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_lt_div_iff₀ hp hl]
    have hC : C ≤ |C| := le_abs_self C
    calc C * Real.log (x + 2) ≤ |C| * Real.log (x + 2) := by gcongr
      _ ≤ |C| * (c / (|C| + 1) * x ^ δ) := by gcongr
      _ < c * x ^ δ := by
        rw [← mul_assoc, mul_div_assoc']
        have : |C| * c / (|C| + 1) < c := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg C]
        nlinarith

/-- **Com o piso de Burnol, nenhum decaimento por potência.** -/
theorem potencia_refutada_de_piso (hP : ATK.ContracaoDN.PisoLog) : ¬ DecaiPotencia := by
  rintro ⟨C, δ, hδ, hle⟩
  obtain ⟨c, hc, N₁, hp⟩ := hP
  obtain ⟨N, hN1, hN, hlt⟩ := log_vence_potencia (C := C) hc hδ N₁
  linarith [hp N hN1, hle N hN]

/-- **Sob ¬RH, nenhum decaimento por potência** (incondicional nesse ramo). -/
theorem potencia_refutada_fora (h : ATK.ZerosTruncados.ZeroForaDaLinha) : ¬ DecaiPotencia :=
  fun hd => ATK.ZerosTruncados.naoRH_iff.mpr h (potencia_implica_rh hd)

/-- A variante "energia" `D_N ≤ E_N/N`, `E_N ≤ C·N^α`, `α < 1`, cai junto. -/
theorem energia_potencia_refutada (hP : ATK.ContracaoDN.PisoLog) {E : ℕ → ℝ}
    (hDE : ∀ N : ℕ, 1 ≤ N → DN N ≤ E N / N) :
    ¬ ∃ C α : ℝ, α < 1 ∧ ∀ N : ℕ, 1 ≤ N → E N ≤ C * (N : ℝ) ^ α := by
  rintro ⟨C, α, hα, hE⟩
  refine potencia_refutada_de_piso hP ⟨C, 1 - α, by linarith, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  calc DN N ≤ E N / N := hDE N hN
    _ ≤ C * (N : ℝ) ^ α / N := by gcongr; exact hE N hN
    _ = C * (N : ℝ) ^ (-(1 - α)) := by
      rw [neg_sub, Real.rpow_sub hN0, Real.rpow_one]; ring

/-- **O alvo correto**: RH ⟺ existe `E` com `D_N ≤ E_N/N` e `E_N = o(N)`. -/
theorem rh_iff_energia_o : RiemannHypothesis ↔
    ∃ E : ℕ → ℝ, (∀ N : ℕ, 1 ≤ N → DN N ≤ E N / N) ∧ Tendsto (fun N => E N / N) atTop (𝓝 0) := by
  constructor
  · intro h
    refine ⟨fun N => N * DN N, fun N hN => ?_, ?_⟩
    · have : (0 : ℝ) < N := by exact_mod_cast hN
      rw [mul_div_cancel_left₀ _ this.ne']
    · refine (ATK.NecessidadeRH.rh_iff_DN.mp h).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (0 : ℝ) < N := by exact_mod_cast hN
      rw [mul_div_cancel_left₀ _ this.ne']
  · rintro ⟨E, hDE, hlim⟩
    refine ATK.BaezDuarteBridge.baezDuarteCriterion ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall DN_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN using hDE N hN

/-! ## A forma produto -/

/-- Para `d > 0`: `d_N → 0` ⟺ a soma dos ganhos logarítmicos diverge. -/
theorem tendsto_zero_iff_soma_log {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) :
    Tendsto d atTop (𝓝 0) ↔
      Tendsto (fun N => ∑ k ∈ range N, -Real.log (d (k + 1) / d k)) atTop atTop := by
  have hsum : ∀ N, ∑ k ∈ range N, -Real.log (d (k + 1) / d k) = Real.log (d 0) - Real.log (d N) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Real.log_div (hd _).ne' (hd _).ne']; ring
  simp_rw [hsum]
  have hexp : d = fun N => Real.exp (Real.log (d N)) := by
    funext N; rw [Real.exp_log (hd N)]
  constructor
  · intro h
    have hl : Tendsto (fun N => Real.log (d N)) atTop atBot := by
      have := (Real.tendsto_log_nhdsGT_zero).comp
        (tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall hd⟩)
      exact this
    exact (tendsto_atTop_add_const_left atTop (Real.log (d 0)) (tendsto_neg_atBot_atTop.comp hl)).congr
      (fun N => by simp [sub_eq_add_neg])
  · intro h
    have hl : Tendsto (fun N => Real.log (d N)) atTop atBot := by
      have := tendsto_atBot_add_const_left atTop (Real.log (d 0)) (tendsto_neg_atTop_atBot.comp h)
      refine this.congr (fun N => ?_)
      simp
    rw [hexp]
    exact Real.tendsto_exp_atBot.comp hl

/-! ## Rota de Möbius: etapas aritméticas -/

/-- **Identidade de Möbius**: `Σ_{1≤k≤m} μ(k) ⌊m/k⌋ = 1` para `m ≥ 1`. -/
theorem moebius_floor (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Ioc 0 m, (ArithmeticFunction.moebius k : ℤ) * ((m / k : ℕ) : ℤ) = 1 := by
  have hcard : ∀ k, ((m / k : ℕ) : ℤ) = ∑ n ∈ Ioc 0 m, if k ∣ n then 1 else 0 := by
    intro k
    rw [← Nat.Ioc_filter_dvd_card_eq_div, sum_boole]
  simp_rw [hcard, mul_sum, mul_boole]
  rw [sum_comm]
  have hdiv : ∀ n ∈ Ioc 0 m, (∑ k ∈ Ioc 0 m, if k ∣ n then (ArithmeticFunction.moebius k : ℤ) else 0) =
      ∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℤ) := by
    intro n hn
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    have hn0 : n ≠ 0 := by simp at hn; omega
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, hn0⟩
    · rintro ⟨h, _⟩
      have := Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hn0)
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h
      simp at hn; omega
  rw [sum_congr rfl hdiv]
  have hone : ∀ n ∈ Ioc 0 m, ∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℤ) = if n = 1 then 1 else 0 := by
    intro n hn
    have := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply, one_apply] at this
    exact this
  rw [sum_congr rfl hone, sum_ite_eq']
  simp; omega

/-- **Telescopagem**: `Σ_{m≥N} 1/(m(m+1)) = 1/N` para `N ≥ 1`. -/
theorem hasSum_telescopica (N : ℕ) (hN : 1 ≤ N) :
    HasSum (fun j : ℕ => 1 / (((N + j : ℕ) : ℝ) * ((N + j : ℕ) + 1))) (1 / N) := by
  have hpart : ∀ M, ∑ j ∈ range M, 1 / (((N + j : ℕ) : ℝ) * ((N + j : ℕ) + 1)) =
      1 / N - 1 / ((N + M : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih]
      have h1 : (0 : ℝ) < ((N + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + M)
      push_cast
      field_simp
      ring
  have hnn : ∀ j, 0 ≤ 1 / (((N + j : ℕ) : ℝ) * ((N + j : ℕ) + 1)) := fun j => by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  simp_rw [hpart]
  have : Tendsto (fun M : ℕ => 1 / ((N + M : ℕ) : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat N)
    refine this.congr (fun M => ?_); simp [add_comm]
  simpa using tendsto_const_nhds.sub this

/-- `∫_m^{m+1} y^{−2} dy = 1/(m(m+1))`. -/
theorem integral_inv_sq (m : ℝ) (hm : 0 < m) :
    ∫ y in m..(m + 1), (y ^ 2)⁻¹ = 1 / (m * (m + 1)) := by
  have hderiv : ∀ y ∈ Set.uIcc m (m + 1), HasDerivAt (fun y : ℝ => -y⁻¹) ((y ^ 2)⁻¹) y := by
    intro y hy
    have hy0 : y ≠ 0 := by
      rw [Set.uIcc_of_le (by linarith)] at hy; linarith [hy.1]
    convert (hasDerivAt_inv hy0).neg using 1
    simp
  have hint : IntervalIntegrable (fun y : ℝ => (y ^ 2)⁻¹) MeasureTheory.volume m (m + 1) := by
    refine (ContinuousOn.intervalIntegrable ?_)
    refine ContinuousOn.inv₀ (continuousOn_pow 2) (fun y hy => ?_)
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact (pow_pos (by linarith [hy.1]) 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp; ring

/-- **A cota uniforme proposta é falsa (sob Burnol)**: se `D_N ≤ Σ_{m≥N} B_N(m)²/(m(m+1))` e
`|B_N(m)| ≤ C·N^{1/2−ε}` para todo `m ≥ N`, então `D_N ≤ C²·N^{−2ε}`, o que o piso proíbe. -/
theorem uniforme_refutada (hP : ATK.ContracaoDN.PisoLog) (B : ℕ → ℕ → ℝ)
    (hcadeia : ∀ N : ℕ, 1 ≤ N →
      Summable (fun j : ℕ => B N (N + j) ^ 2 / (((N + j : ℕ) : ℝ) * ((N + j : ℕ) + 1))) ∧
      DN N ≤ ∑' j : ℕ, B N (N + j) ^ 2 / (((N + j : ℕ) : ℝ) * ((N + j : ℕ) + 1))) :
    ¬ ∃ C ε : ℝ, 0 < ε ∧ ∀ N : ℕ, 1 ≤ N → ∀ j : ℕ, |B N (N + j)| ≤ C * (N : ℝ) ^ (1 / 2 - ε) := by
  rintro ⟨C, ε, hε, hB⟩
  refine potencia_refutada_de_piso hP ⟨C ^ 2, 2 * ε, by linarith, fun N hN => ?_⟩
  obtain ⟨hs, hle⟩ := hcadeia N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : (C * (N : ℝ) ^ (1 / 2 - ε)) ^ 2 * (1 / N) = C ^ 2 * (N : ℝ) ^ (-(2 * ε)) := by
    have e1 : ((N : ℝ) ^ (1 / 2 - ε)) ^ 2 = (N : ℝ) ^ (1 - 2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
    have e2 : (N : ℝ) ^ (1 - 2 * ε) * (1 / N) = (N : ℝ) ^ (-(2 * ε)) := by
      rw [Real.rpow_sub hN0, Real.rpow_one, Real.rpow_neg hN0.le]
      have : (0 : ℝ) < (N : ℝ) ^ (2 * ε) := Real.rpow_pos_of_pos hN0 _
      field_simp
    rw [mul_pow, e1, mul_assoc, e2]
  have hbound : ∀ j, B N (N + j) ^ 2 / (((N + j : ℕ) : ℝ) * ((N + j : ℕ) + 1)) ≤
      (C * (N : ℝ) ^ (1 / 2 - ε)) ^ 2 * (1 / (((N + j : ℕ) : ℝ) * ((N + j : ℕ) + 1))) := by
    intro j
    rw [mul_one_div]
    have hpos : (0 : ℝ) < ((N + j : ℕ) : ℝ) * ((N + j : ℕ) + 1) := by positivity
    refine div_le_div_of_nonneg_right ?_ hpos.le
    rw [← sq_abs]
    have h0 := abs_nonneg (B N (N + j))
    exact pow_le_pow_left₀ h0 (hB N hN j) 2
  have hsum := (hasSum_telescopica N hN).mul_left ((C * (N : ℝ) ^ (1 / 2 - ε)) ^ 2)
  calc DN N ≤ _ := hle
    _ ≤ ∑' j : ℕ, (C * (N : ℝ) ^ (1 / 2 - ε)) ^ 2 *
          (1 / (((N + j : ℕ) : ℝ) * ((N + j : ℕ) + 1))) := hs.tsum_le_tsum hbound hsum.summable
    _ = (C * (N : ℝ) ^ (1 / 2 - ε)) ^ 2 * (1 / N) := hsum.tsum_eq
    _ = C ^ 2 * (N : ℝ) ^ (-(2 * ε)) := hK

end ATK.SetaDN

#print axioms ATK.SetaDN.potencia_implica_rh
#print axioms ATK.SetaDN.potencia_refutada_de_piso
#print axioms ATK.SetaDN.potencia_refutada_fora
#print axioms ATK.SetaDN.energia_potencia_refutada
#print axioms ATK.SetaDN.rh_iff_energia_o
#print axioms ATK.SetaDN.tendsto_zero_iff_soma_log
#print axioms ATK.SetaDN.moebius_floor
#print axioms ATK.SetaDN.hasSum_telescopica
#print axioms ATK.SetaDN.integral_inv_sq
#print axioms ATK.SetaDN.uniforme_refutada

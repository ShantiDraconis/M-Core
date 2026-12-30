import Mathlib
import ATK.ExponentialPolynomialExact20261230

/-!
# Constante ótima de absorção de prefatores polinomiais (Yang–Mills, 30/12/2026)

Para `N : ℕ` e uma perda espectral `δ = m − r > 0`, a menor constante `K` com
`(1 + t)^N ≤ K · e^{δ t}` para todo `t ≥ 0` é
`K(N, δ) = 1` se `N ≤ δ` e `K(N, δ) = (N/δ)^N · e^{δ − N}` se `N > δ`,
atingida em `t* = max 0 (N/δ − 1)`.

A cota usa só `x ≤ e^{x − 1}` (a forma exponencial de `log x ≤ x − 1`), sem derivadas.
A inversão `C ↦ δ` é dada por existência e unicidade, sem a função de Lambert.
-/

namespace ATK.YMConstanteOtima

open Real Set

/-- `K(N, δ)`. -/
noncomputable def optimalConstant (N : ℕ) (δ : ℝ) : ℝ :=
  if (N : ℝ) ≤ δ then 1 else ((N : ℝ) / δ) ^ N * exp (δ - N)

/-- `t*(N, δ) = max 0 (N/δ − 1)`. -/
noncomputable def optimalTime (N : ℕ) (δ : ℝ) : ℝ := max 0 ((N : ℝ) / δ - 1)

theorem optimalConstant_pos (N : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < optimalConstant N δ := by
  unfold optimalConstant
  split_ifs
  · exact one_pos
  · have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact mul_pos (pow_pos (div_pos (by linarith) hδ) N) (exp_pos _)

/-- `x ≤ e^{x − 1}` para todo `x`, a forma exponencial de `log x ≤ x − 1`. -/
theorem le_exp_sub_one (x : ℝ) : x ≤ exp (x - 1) := by
  have := add_one_le_exp (x - 1); linarith

/-- **Absorção**: `(1 + t)^N ≤ K(N, δ) · e^{δ t}` para `t ≥ 0`. -/
theorem optimal_absorb (N : ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ N ≤ optimalConstant N δ * exp (δ * t) := by
  unfold optimalConstant
  split_ifs with h
  · -- `1 + t ≤ e^t` e `N t ≤ δ t`
    calc (1 + t) ^ N ≤ exp t ^ N := by
          apply pow_le_pow_left₀ (by linarith)
          have := add_one_le_exp t; linarith
      _ = exp (N * t) := (exp_nat_mul t N).symm
      _ ≤ exp (δ * t) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right h ht)
      _ = 1 * exp (δ * t) := (one_mul _).symm
  · rw [not_le] at h
    have hN : (0 : ℝ) < N := lt_trans hδ h
    set x := δ * (1 + t) / N with hx
    have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hδ.le (by linarith)) hN.le
    have h1 : 1 + t = (N : ℝ) / δ * x := by
      rw [hx]; field_simp
    calc (1 + t) ^ N = ((N : ℝ) / δ) ^ N * x ^ N := by rw [h1, mul_pow]
      _ ≤ ((N : ℝ) / δ) ^ N * exp (x - 1) ^ N := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg hN.le hδ.le) N)
          exact pow_le_pow_left₀ hx0 (le_exp_sub_one x) N
      _ = ((N : ℝ) / δ) ^ N * exp (δ - N + δ * t) := by
          rw [← exp_nat_mul]
          congr 2
          rw [hx]; field_simp; ring
      _ = ((N : ℝ) / δ) ^ N * exp (δ - N) * exp (δ * t) := by
          rw [exp_add, mul_assoc]

/-- **Atingida** em `t*`. -/
theorem optimal_attained (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (1 + optimalTime N δ) ^ N = optimalConstant N δ * exp (δ * optimalTime N δ) := by
  unfold optimalConstant optimalTime
  split_ifs with h
  · have : (N : ℝ) / δ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hδ]; exact h
    rw [max_eq_left this]; simp
  · rw [not_le] at h
    have hpos : 0 ≤ (N : ℝ) / δ - 1 := by
      rw [sub_nonneg, one_le_div hδ]; exact h.le
    rw [max_eq_right hpos]
    have e1 : 1 + ((N : ℝ) / δ - 1) = N / δ := by ring
    have e2 : δ * ((N : ℝ) / δ - 1) = N - δ := by field_simp
    rw [e1, e2, mul_assoc, ← exp_add]
    simp

theorem optimalTime_nonneg (N : ℕ) (δ : ℝ) : 0 ≤ optimalTime N δ := le_max_left _ _

/-- **Minimalidade**: toda constante de absorção é pelo menos `K(N, δ)`. -/
theorem optimal_minimal (N : ℕ) {δ C : ℝ} (hδ : 0 < δ)
    (hC : ∀ t, 0 ≤ t → (1 + t) ^ N ≤ C * exp (δ * t)) : optimalConstant N δ ≤ C := by
  have h := hC _ (optimalTime_nonneg N δ)
  rw [optimal_attained N hδ] at h
  exact le_of_mul_le_mul_right h (exp_pos _)

/-- `K(N, ·)` é antítona em `δ > 0`. -/
theorem optimal_antitone (N : ℕ) : AntitoneOn (optimalConstant N) (Ioi 0) := by
  intro δ₁ h₁ δ₂ h₂ h12
  apply optimal_minimal N (show (0:ℝ) < δ₂ from h₂)
  intro t ht
  calc (1 + t) ^ N ≤ optimalConstant N δ₁ * exp (δ₁ * t) := optimal_absorb N h₁ ht
    _ ≤ optimalConstant N δ₁ * exp (δ₂ * t) := by
        apply mul_le_mul_of_nonneg_left _ (optimalConstant_pos N h₁).le
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right h12 ht)

/-- **Orçamento espectral**: com massa `m` e taxa `r < m`, o prefator polinomial
`(1 + t)^N e^{−m t}` cabe em `C e^{−r t}` para todo `t ≥ 0` exatamente quando
`K(N, m − r) ≤ C`. -/
theorem spectral_budget_iff (N : ℕ) {m r C : ℝ} (h : r < m) :
    (∀ t, 0 ≤ t → (1 + t) ^ N * exp (-(m * t)) ≤ C * exp (-(r * t))) ↔
      optimalConstant N (m - r) ≤ C := by
  have hδ : 0 < m - r := sub_pos.mpr h
  have key : ∀ t, (1 + t) ^ N * exp (-(m * t)) ≤ C * exp (-(r * t)) ↔
      (1 + t) ^ N ≤ C * exp ((m - r) * t) := by
    intro t
    have hm : exp (-(m * t)) * exp (m * t) = 1 := by rw [← exp_add]; simp
    constructor
    · intro h'
      have := mul_le_mul_of_nonneg_right h' (exp_pos (m * t)).le
      rw [mul_assoc, hm, mul_one, mul_assoc, ← exp_add] at this
      convert this using 3; ring
    · intro h'
      have := mul_le_mul_of_nonneg_right h' (exp_pos (-(m * t))).le
      rw [mul_assoc, ← exp_add] at this
      convert this using 3; ring
  constructor
  · intro hb
    exact optimal_minimal N hδ fun t ht => (key t).mp (hb t ht)
  · intro hK t ht
    exact (key t).mpr ((optimal_absorb N hδ ht).trans
      (mul_le_mul_of_nonneg_right hK (exp_pos _).le))

/-- **Unicidade**: `K(N, m − r)` é a menor constante do orçamento espectral. -/
theorem spectral_budget_unique (N : ℕ) {m r : ℝ} (h : r < m) :
    IsLeast {C | ∀ t, 0 ≤ t → (1 + t) ^ N * exp (-(m * t)) ≤ C * exp (-(r * t))}
      (optimalConstant N (m - r)) :=
  ⟨(spectral_budget_iff N h).mpr le_rfl, fun _ hC => (spectral_budget_iff N h).mp hC⟩

/-! ## Inversão da constante em função da perda espectral -/

/-- Fórmula fechada em `0 < δ ≤ N`. -/
theorem optimalConstant_of_le (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ N) :
    optimalConstant N δ = ((N : ℝ) / δ) ^ N * exp (δ - N) := by
  unfold optimalConstant
  split_ifs with h'
  · have : δ = N := le_antisymm h h'
    subst this
    rw [div_self hδ.ne']; simp
  · rfl

/-- `K(N, ·)` é estritamente decrescente em `(0, N]` (para `N ≥ 1`), por `log y > 1 − 1/y`. -/
theorem optimal_strictAntiOn (N : ℕ) (hN : 1 ≤ N) :
    StrictAntiOn (optimalConstant N) (Ioc 0 (N : ℝ)) := by
  intro δ₁ h₁ δ₂ h₂ h12
  rw [optimalConstant_of_le N h₁.1 h₁.2, optimalConstant_of_le N h₂.1 h₂.2]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hd1 := h₁.1; have hd2 := h₂.1
  -- comparar os logaritmos: g(δ) = N log (N/δ) + δ − N
  have hlog : ∀ δ : ℝ, 0 < δ → ((N : ℝ) / δ) ^ N * exp (δ - N) =
      exp (N * log ((N : ℝ) / δ) + (δ - N)) := by
    intro δ hδ
    rw [exp_add, ← log_rpow (div_pos hNr hδ), exp_log (rpow_pos_of_pos (div_pos hNr hδ) _),
      rpow_natCast]
  rw [hlog δ₂ hd2, hlog δ₁ hd1, exp_lt_exp]
  -- N log(δ₂/δ₁) > δ₂ − δ₁
  have hy : 1 < δ₂ / δ₁ := (one_lt_div hd1).mpr h12
  have hl : 1 - δ₁ / δ₂ < log (δ₂ / δ₁) := by
    have := log_lt_sub_one_of_pos (div_pos hd1 hd2) (by
      intro he; rw [div_eq_one_iff_eq hd2.ne'] at he; linarith)
    rw [log_div hd1.ne' hd2.ne'] at this
    rw [log_div hd2.ne' hd1.ne']; linarith
  have hsplit : log ((N : ℝ) / δ₁) = log ((N : ℝ) / δ₂) + log (δ₂ / δ₁) := by
    rw [← log_mul (div_pos hNr hd2).ne' (div_pos hd2 hd1).ne']
    congr 1; field_simp
  rw [hsplit]
  have hk : (δ₂ - δ₁) ≤ N * (1 - δ₁ / δ₂) := by
    have : N * (1 - δ₁ / δ₂) = (N / δ₂) * (δ₂ - δ₁) := by field_simp
    rw [this]
    have : 1 ≤ (N : ℝ) / δ₂ := (one_le_div hd2).mpr h₂.2
    nlinarith
  have : N * (1 - δ₁ / δ₂) < N * log (δ₂ / δ₁) := mul_lt_mul_of_pos_left hl hNr
  nlinarith

theorem optimal_continuousOn (N : ℕ) : ContinuousOn (optimalConstant N) (Ioc 0 (N : ℝ)) := by
  have : EqOn (optimalConstant N) (fun δ => ((N : ℝ) / δ) ^ N * exp (δ - N)) (Ioc 0 (N : ℝ)) :=
    fun δ h => optimalConstant_of_le N h.1 h.2
  refine ContinuousOn.congr ?_ this
  apply ContinuousOn.mul
  · apply ContinuousOn.pow
    exact continuousOn_const.div continuousOn_id fun δ h => h.1.ne'
  · exact (continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn

/-- **Inversão**: para `N ≥ 1` e `C > 1` existe uma única perda espectral `δ ∈ (0, N)` com
`K(N, δ) = C`. -/
theorem constant_inverse_existsUnique (N : ℕ) (hN : 1 ≤ N) {C : ℝ} (hC : 1 < C) :
    ∃! δ, δ ∈ Ioo 0 (N : ℝ) ∧ optimalConstant N δ = C := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set δ₀ := (N : ℝ) * exp (-(N : ℝ)) / C with hδ₀
  have hδ₀pos : 0 < δ₀ := div_pos (mul_pos hNr (exp_pos _)) (by linarith)
  have hδ₀lt : δ₀ < N := by
    rw [hδ₀, div_lt_iff₀ (by linarith)]
    have : exp (-(N : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  -- K(N, δ₀) ≥ C
  have hKδ₀ : C ≤ optimalConstant N δ₀ := by
    rw [optimalConstant_of_le N hδ₀pos hδ₀lt.le]
    have hq : 1 ≤ (N : ℝ) / δ₀ := (one_le_div hδ₀pos).mpr hδ₀lt.le
    have hpow : (N : ℝ) / δ₀ ≤ ((N : ℝ) / δ₀) ^ N := le_self_pow₀ hq (by omega)
    have hexp : exp (-(N : ℝ)) ≤ exp (δ₀ - N) := exp_le_exp.mpr (by linarith)
    have hval : (N : ℝ) / δ₀ * exp (-(N : ℝ)) = C := by
      rw [hδ₀]; field_simp
    calc C = (N : ℝ) / δ₀ * exp (-(N : ℝ)) := hval.symm
      _ ≤ ((N : ℝ) / δ₀) ^ N * exp (δ₀ - N) :=
        mul_le_mul hpow hexp (exp_pos _).le (by positivity)
  have hKN : optimalConstant N N = 1 := by unfold optimalConstant; simp
  -- valor intermediário em [δ₀, N]
  have hcont : ContinuousOn (optimalConstant N) (Icc δ₀ N) :=
    (optimal_continuousOn N).mono fun x hx => ⟨lt_of_lt_of_le hδ₀pos hx.1, hx.2⟩
  obtain ⟨δ, hδmem, hδ⟩ := intermediate_value_Icc' hδ₀lt.le hcont
    ⟨by rw [hKN]; exact hC.le, hKδ₀⟩
  have hδpos : 0 < δ := lt_of_lt_of_le hδ₀pos hδmem.1
  have hδltN : δ < N := by
    rcases lt_or_eq_of_le hδmem.2 with h | h
    · exact h
    · rw [h, hKN] at hδ; linarith
  refine ⟨δ, ⟨⟨hδpos, hδltN⟩, hδ⟩, ?_⟩
  rintro δ' ⟨⟨h1, h2⟩, h3⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := optimal_strictAntiOn N hN ⟨h1, h2.le⟩ ⟨hδpos, hδltN.le⟩ hlt; linarith
  · have := optimal_strictAntiOn N hN ⟨hδpos, hδltN.le⟩ ⟨h1, h2.le⟩ hgt; linarith



/-! ## Ligação com `ATK.ExponentialPolynomialExact20261230`

`ATK.OSPolynomialClustering.polynomial_absorb` (outra frente) dá alguma constante `A` com
`C (1 + t)^N e^{−m t} ≤ A e^{−r t}`; `ATK.OSPolynomialClustering.lacuna_OS_polynomial` a usa na
lacuna OS. Aqui a menor dessas constantes é exatamente `C · K(N, m − r)`. -/

theorem polynomial_absorb_optimal (N : ℕ) {m r C : ℝ} (hr : r < m) (hC : 0 < C) :
    IsLeast {A : ℝ | ∀ t, 0 ≤ t → C * (1 + t) ^ N * exp (-(m * t)) ≤ A * exp (-(r * t))}
      (C * optimalConstant N (m - r)) := by
  constructor
  · intro t ht
    have := (spectral_budget_iff N hr).mpr le_rfl t ht
    calc C * (1 + t) ^ N * exp (-(m * t)) = C * ((1 + t) ^ N * exp (-(m * t))) := by ring
      _ ≤ C * (optimalConstant N (m - r) * exp (-(r * t))) := mul_le_mul_of_nonneg_left this hC.le
      _ = C * optimalConstant N (m - r) * exp (-(r * t)) := by ring
  · intro A hA
    have hK : optimalConstant N (m - r) ≤ A / C := by
      apply (spectral_budget_iff N hr).mp
      intro t ht
      have h := hA t ht
      rw [div_mul_eq_mul_div, le_div_iff₀ hC]
      calc (1 + t) ^ N * exp (-(m * t)) * C = C * (1 + t) ^ N * exp (-(m * t)) := by ring
        _ ≤ A * exp (-(r * t)) := h
    rw [le_div_iff₀ hC] at hK
    linarith

/-- A constante existencial da outra frente nunca é menor que `C · K(N, m − r)`. -/
theorem polynomial_absorb_ge_optimal (N : ℕ) {m r C : ℝ} (hr : r < m) (hC : 0 < C) :
    ∃ A, (∀ t, 0 ≤ t → C * (1 + t) ^ N * exp (-(m * t)) ≤ A * exp (-(r * t))) ∧
      C * optimalConstant N (m - r) ≤ A := by
  obtain ⟨A, hA⟩ := ATK.OSPolynomialClustering.polynomial_absorb hr hC.le N
  exact ⟨A, hA, (polynomial_absorb_optimal N hr hC).2 hA⟩

end ATK.YMConstanteOtima

#print axioms ATK.YMConstanteOtima.optimal_absorb
#print axioms ATK.YMConstanteOtima.optimal_attained
#print axioms ATK.YMConstanteOtima.optimal_minimal
#print axioms ATK.YMConstanteOtima.optimal_antitone
#print axioms ATK.YMConstanteOtima.spectral_budget_iff
#print axioms ATK.YMConstanteOtima.spectral_budget_unique
#print axioms ATK.YMConstanteOtima.optimal_strictAntiOn
#print axioms ATK.YMConstanteOtima.constant_inverse_existsUnique
#print axioms ATK.YMConstanteOtima.polynomial_absorb_optimal
#print axioms ATK.YMConstanteOtima.polynomial_absorb_ge_optimal

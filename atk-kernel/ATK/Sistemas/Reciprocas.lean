import ATK.Sistemas.Leis

/-!
# Recíprocas das leis compartilhadas (compressão e expoente)

`CompressaoReciproca` (obrigação de `ATK.Sistemas.Leis`): se `D (n+1) = (1 − a n) D n`,
`D 0 > 0` e `a n ∈ [0, 1)`, então `D N → 0` força `Σ a n = ∞`.

Prova (contrapositiva): com `Σ a n` limitada, `a n → 0`; a partir de `N₀` vale `a n ≤ 1/2` e
`1 − x ≥ e^{−2x}` em `[0, 1/2]`; então `D (N₀ + m) ≥ D N₀ · e^{−2b} > 0` para todo `m`, e `D` não
tende a 0. Com `compressao_anula`, fica a equivalência exata
`D N → 0 ⇔ Σ a n = ∞` para `a n ∈ [0, 1)` e `D 0 > 0`.
-/

open Filter Topology Finset

namespace ATK.Sistemas.Leis

theorem exp_neg_two_mul_le {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have hpos : 0 < 1 + 2 * x := by linarith
  have h2 : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  rw [h2]
  calc (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 - x := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith [mul_nonneg hx (show (0 : ℝ) ≤ 1 - 2 * x by linarith)]

theorem compressao_reciproca : CompressaoReciproca := by
  intro D a h hD0 ha hD
  set S : ℕ → ℝ := fun N => ∑ n ∈ range N, a n with hS
  have hmono : Monotone S := monotone_nat_of_le_succ fun n => by
    simp only [hS, sum_range_succ]
    linarith [(ha n).1]
  by_contra hne
  have hlim : ∃ b, ∀ N, S N < b := by
    by_contra hb
    push_neg at hb
    exact hne (tendsto_atTop_atTop_of_monotone hmono hb)
  obtain ⟨b, hb⟩ := hlim
  have hsum : Summable a := summable_of_sum_range_le (fun n => (ha n).1) (fun n => (hb n).le)
  have ha0 : Tendsto a atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hev : ∀ᶠ n in atTop, a n ≤ 1 / 2 := ha0 (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  -- `D N₀ > 0`: todos os fatores `1 − a n` são positivos.
  have hDN₀ : 0 < D N₀ := by
    rw [compressao_produto h N₀]
    exact mul_pos hD0 (prod_pos fun n _ => by linarith [(ha n).2])
  -- Cauda a partir de `N₀`.
  have h' : ∀ n, D (N₀ + (n + 1)) = (1 - a (N₀ + n)) * D (N₀ + n) := fun n => h (N₀ + n)
  have hcauda : ∀ m, D (N₀ + m) = D N₀ * ∏ n ∈ range m, (1 - a (N₀ + n)) := by
    intro m
    have := compressao_produto (D := fun k => D (N₀ + k)) (a := fun k => a (N₀ + k)) h' m
    simpa using this
  have hfator : ∀ n, Real.exp (-2 * a (N₀ + n)) ≤ 1 - a (N₀ + n) := fun n =>
    exp_neg_two_mul_le (ha (N₀ + n)).1 (hN₀ (N₀ + n) (Nat.le_add_right N₀ n))
  have hsoma : ∀ m, ∑ n ∈ range m, a (N₀ + n) ≤ b := by
    intro m
    have hsplit := sum_range_add a N₀ m
    have hS0 : 0 ≤ ∑ n ∈ range N₀, a n := sum_nonneg fun n _ => (ha n).1
    have := hb (N₀ + m)
    simp only [hS] at this
    linarith
  have hpiso : ∀ m, D N₀ * Real.exp (-2 * b) ≤ D (N₀ + m) := by
    intro m
    rw [hcauda m]
    refine mul_le_mul_of_nonneg_left ?_ hDN₀.le
    calc Real.exp (-2 * b) ≤ Real.exp (-2 * ∑ n ∈ range m, a (N₀ + n)) := by
          apply Real.exp_le_exp.mpr
          linarith [hsoma m]
      _ = ∏ n ∈ range m, Real.exp (-2 * a (N₀ + n)) := by
          rw [mul_sum, Real.exp_sum]
      _ ≤ ∏ n ∈ range m, (1 - a (N₀ + n)) :=
          prod_le_prod₀ (fun n _ => (Real.exp_pos _).le) (fun n _ => hfator n)
  have hc : 0 < D N₀ * Real.exp (-2 * b) := mul_pos hDN₀ (Real.exp_pos _)
  have hev2 : ∀ᶠ N in atTop, D N < D N₀ * Real.exp (-2 * b) := hD (Iio_mem_nhds hc)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev2
  have h1 := hM (N₀ + M) (Nat.le_add_left M N₀)
  have h2 := hpiso M
  exact absurd h1 (not_lt.mpr h2)

/-- Equivalência exata da compressão: para `a n ∈ [0, 1)` e `D 0 > 0`,
`D N → 0 ⇔ Σ a n = ∞`. -/
theorem compressao_iff {D a : ℕ → ℝ} (h : ∀ n, D (n + 1) = (1 - a n) * D n) (hD0 : 0 < D 0)
    (ha : ∀ n, 0 ≤ a n ∧ a n < 1) :
    Tendsto D atTop (𝓝 0) ↔ Tendsto (fun N => ∑ n ∈ range N, a n) atTop atTop :=
  ⟨compressao_reciproca D a h hD0 ha,
    compressao_anula h hD0.le (fun n => ⟨(ha n).1, (ha n).2.le⟩)⟩


/-! ## Expoente polinomial

`expoente T = limsup (log T n / log n)` em `EReal`. Para `T ≥ 1`: expoente finito ⇔ cota
polinomial `T n ≤ C nᵏ` a partir de algum ponto. -/

theorem log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

theorem expoente_polinomial : ExpoentePolinomial := by
  intro T hT
  constructor
  · intro hlt
    obtain ⟨r, hr, -⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hev := eventually_lt_of_limsup_lt hr
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨⌈r⌉₊, 1, Filter.eventually_atTop.mpr ⟨max N 2, fun n hn => ?_⟩⟩
    have hn2 : 2 ≤ n := le_of_max_le_right hn
    have hlog := log_nat_pos hn2
    have hq : Real.log (T n) / Real.log n < r := EReal.coe_lt_coe_iff.mp (hN n (le_of_max_le_left hn))
    have hTpos : 0 < T n := lt_of_lt_of_le one_pos (hT n)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h1 : Real.log (T n) < r * Real.log n := (div_lt_iff₀ hlog).mp hq
    have h2 : T n < (n : ℝ) ^ r := by
      rw [Real.rpow_def_of_pos hnpos, ← Real.exp_log hTpos]
      exact Real.exp_lt_exp.mpr (by linarith)
    have h3 : (n : ℝ) ^ r ≤ (n : ℝ) ^ (⌈r⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (Nat.le_ceil r)
    rw [Real.rpow_natCast] at h3
    linarith
  · rintro ⟨k, C, hC⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
    have hCpos : 0 < C := by
      have h := hN (max N 1) (le_max_left _ _)
      have hpow : 0 < ((max N 1 : ℕ) : ℝ) ^ k := pow_pos (by exact_mod_cast (show 0 < max N 1 by omega)) k
      have : 0 < C * ((max N 1 : ℕ) : ℝ) ^ k := lt_of_lt_of_le one_pos ((hT _).trans h)
      exact pos_of_mul_pos_left this hpow.le
    set B : ℝ := |Real.log C| / Real.log 2 + k with hB
    have hle : expoente T ≤ (B : EReal) := by
      unfold expoente
      refine limsup_le_of_le (h := Filter.eventually_atTop.mpr ⟨max N 2, fun n hn => ?_⟩)
      have hn2 : 2 ≤ n := le_of_max_le_right hn
      have hlog := log_nat_pos hn2
      have hlog2 : Real.log 2 ≤ Real.log n :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hTpos : 0 < T n := lt_of_lt_of_le one_pos (hT n)
      have hb := hN n (le_of_max_le_left hn)
      have h1 : Real.log (T n) ≤ Real.log C + k * Real.log n := by
        have := Real.log_le_log hTpos hb
        rwa [Real.log_mul hCpos.ne' (pow_pos hnpos k).ne', Real.log_pow] at this
      have h2 : Real.log C / Real.log n ≤ |Real.log C| / Real.log 2 := by
        calc Real.log C / Real.log n ≤ |Real.log C| / Real.log n :=
              div_le_div_of_nonneg_right (le_abs_self _) hlog.le
          _ ≤ |Real.log C| / Real.log 2 := div_le_div_of_nonneg_left (abs_nonneg _) hl2 hlog2
      beta_reduce
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [div_le_iff₀ hlog]
      have : Real.log C ≤ |Real.log C| / Real.log 2 * Real.log n := by
        have := (div_le_iff₀ hlog).mp h2; linarith
      have hBL : B * Real.log n = |Real.log C| / Real.log 2 * Real.log n + k * Real.log n := by
        rw [hB]; ring
      linarith
    exact lt_of_le_of_lt hle (EReal.coe_lt_top B)

end ATK.Sistemas.Leis

#print axioms ATK.Sistemas.Leis.exp_neg_two_mul_le
#print axioms ATK.Sistemas.Leis.compressao_reciproca
#print axioms ATK.Sistemas.Leis.compressao_iff
#print axioms ATK.Sistemas.Leis.expoente_polinomial

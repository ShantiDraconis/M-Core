import ATK.Sistemas.Leis
import Mathlib.Analysis.SpecialFunctions.Pow.Real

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


/-- Exact zero at a finite index persists; the limit is not used as a
substitute for this finite event. -/
theorem compressao_zero_persistente {D a : ℕ → ℝ}
    (h : ∀ n, D (n + 1) = (1 - a n) * D n)
    {N : ℕ} (hN : D N = 0) : ∀ n, N ≤ n → D n = 0 := by
  have hs : ∀ m : ℕ, D (N + m) = 0 := by
    intro m
    induction m with
    | zero => simpa using hN
    | succ m ih => rw [Nat.add_succ, h, ih, mul_zero]
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hs m

/-- Exact generalization to factors in [0,1]: finite annihilation or genuine
divergence of the cumulative compression, and no third alternative. -/
theorem compressao_iff_anulacao_finita_ou_divergencia {D a : ℕ → ℝ}
    (h : ∀ n, D (n + 1) = (1 - a n) * D n) (hD0 : 0 < D 0)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) :
    Tendsto D atTop (𝓝 0) ↔
      (∃ k, a k = 1) ∨ Tendsto (fun N => ∑ n ∈ range N, a n) atTop atTop := by
  constructor
  · intro hD
    by_cases hf : ∃ k, a k = 1
    · exact Or.inl hf
    · have hlt : ∀ n, 0 ≤ a n ∧ a n < 1 := fun n =>
        ⟨(ha n).1, lt_of_le_of_ne (ha n).2 (fun he => hf ⟨n, he⟩)⟩
      exact Or.inr ((compressao_iff h hD0 hlt).mp hD)
  · rintro (⟨k, hk⟩ | hs)
    · have hz : D (k + 1) = 0 := by rw [h, hk, sub_self, zero_mul]
      apply tendsto_const_nhds.congr'
      exact eventually_atTop.mpr
        ⟨k + 1, fun n hn => (compressao_zero_persistente h hz n hn).symm⟩
    · exact compressao_anula h hD0.le ha hs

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

/-! ## Lei `a_N ≥ c/(N log N)` ⇒ `D_N → 0`

Telescópio: `log log (n+1) − log log n ≤ 1/(n log n)` para `n ≥ 2`; logo
`Σ_{N₀ ≤ n < N} c/(n log n) ≥ c (log log N − log log N₀) → ∞`. Ordem exata: a soma parcial cresce
pelo menos como `c · log log N`. -/

theorem loglog_passo {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n) ≤ 1 / ((n : ℝ) * Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy : 0 < Real.log (n : ℝ) := log_nat_pos hn
  have hxy : Real.log (n : ℝ) < Real.log ((n : ℝ) + 1) := Real.log_lt_log hn0 (by linarith)
  have hx : 0 < Real.log ((n : ℝ) + 1) := hy.trans hxy
  have h1 : Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)
      ≤ Real.log ((n : ℝ) + 1) / Real.log n - 1 := by
    rw [← Real.log_div hx.ne' hy.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h2 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (x := (n : ℝ) + 1) (y := (n : ℝ)) (by positivity) hn0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
    have he : ((n : ℝ) + 1) / n - 1 = 1 / n := by
      rw [add_div, div_self hn0.ne']; ring
    linarith
  have h3 : Real.log ((n : ℝ) + 1) / Real.log n - 1 = (Real.log ((n : ℝ) + 1) - Real.log n) / Real.log n := by
    rw [sub_div, div_self hy.ne']
  rw [h3] at h1
  calc _ ≤ (Real.log ((n : ℝ) + 1) - Real.log n) / Real.log n := h1
    _ ≤ (1 / n) / Real.log n := div_le_div_of_nonneg_right h2 hy.le
    _ = 1 / ((n : ℝ) * Real.log n) := by rw [div_div]

theorem soma_NlogN_diverge {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {c : ℝ} (hc : 0 < c) {N₀ : ℕ}
    (hN₀ : 2 ≤ N₀) (hlow : ∀ n, N₀ ≤ n → c / ((n : ℝ) * Real.log n) ≤ a n) :
    Tendsto (fun N => ∑ n ∈ range N, a n) atTop atTop := by
  have hcota : ∀ m, c * (Real.log (Real.log ((N₀ + m : ℕ) : ℝ)) - Real.log (Real.log (N₀ : ℝ)))
      ≤ ∑ n ∈ range (N₀ + m), a n := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, sub_self, mul_zero]
      exact sum_nonneg fun n _ => ha n
    | succ m ih =>
      have hk : 2 ≤ N₀ + m := by omega
      have hp := loglog_passo hk
      have hl := hlow (N₀ + m) (by omega)
      rw [show N₀ + (m + 1) = N₀ + m + 1 by omega, sum_range_succ]
      have hcast : ((N₀ + m + 1 : ℕ) : ℝ) = ((N₀ + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hmul : c * (Real.log (Real.log (((N₀ + m : ℕ) : ℝ) + 1)) - Real.log (Real.log ((N₀ + m : ℕ) : ℝ)))
          ≤ c / (((N₀ + m : ℕ) : ℝ) * Real.log ((N₀ + m : ℕ) : ℝ)) := by
        calc _ ≤ c * (1 / (((N₀ + m : ℕ) : ℝ) * Real.log ((N₀ + m : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hp hc.le
          _ = _ := by rw [mul_one_div]
      simp only [mul_sub] at ih hmul ⊢
      linarith
  have hll : Tendsto (fun m : ℕ => Real.log (Real.log ((N₀ + m : ℕ) : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ => ((N₀ + m : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun x hx => le_add_left hx⟩)
    exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h1)
  have hlin : Tendsto (fun m : ℕ => c * (Real.log (Real.log ((N₀ + m : ℕ) : ℝ)) - Real.log (Real.log (N₀ : ℝ))))
      atTop atTop :=
    Tendsto.const_mul_atTop hc (by
      simpa only [sub_eq_add_neg] using hll.atTop_add (tendsto_const_nhds (x := -Real.log (Real.log (N₀ : ℝ)))))
  have hS : Tendsto (fun m : ℕ => ∑ n ∈ range (N₀ + m), a n) atTop atTop :=
    tendsto_atTop_mono hcota hlin
  have hmono : Monotone (fun N => ∑ n ∈ range N, a n) := monotone_nat_of_le_succ fun n => by
    simp only [sum_range_succ]; linarith [ha n]
  refine tendsto_atTop_atTop.mpr fun b => ?_
  obtain ⟨m, hm⟩ := tendsto_atTop_atTop.mp hS b
  exact ⟨N₀ + m, fun N hN => (hm m le_rfl).trans (hmono hN)⟩

/-- **Lei de compressão logarítmica**: se `a_N ∈ [0,1]` e `a_N ≥ c/(N log N)` a partir de `N₀ ≥ 2`
(com `c > 0`), então `D_N → 0`. Para a família de Báez-Duarte, a hipótese concreta
`a_N ≥ c/(N log N)` continua `PROOF_REQUIRED`. -/
theorem lei_NlogN {D a : ℕ → ℝ} (h : ∀ n, D (n + 1) = (1 - a n) * D n) (hD0 : 0 ≤ D 0)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) {c : ℝ} (hc : 0 < c) {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    (hlow : ∀ n, N₀ ≤ n → c / ((n : ℝ) * Real.log n) ≤ a n) :
    Tendsto D atTop (𝓝 0) :=
  compressao_anula h hD0 ha (soma_NlogN_diverge (fun n => (ha n).1) hc hN₀ hlow)

end ATK.Sistemas.Leis

#print axioms ATK.Sistemas.Leis.exp_neg_two_mul_le
#print axioms ATK.Sistemas.Leis.compressao_reciproca
#print axioms ATK.Sistemas.Leis.compressao_iff
#print axioms ATK.Sistemas.Leis.expoente_polinomial
#print axioms ATK.Sistemas.Leis.lei_NlogN

#print axioms ATK.Sistemas.Leis.compressao_zero_persistente
#print axioms ATK.Sistemas.Leis.compressao_iff_anulacao_finita_ou_divergencia

import ATK.GramVasyunin

/-!
# ATK-RH — entrada geral `G_{h,k}` da matriz de Gram de Báez–Duarte

`G_{h,k} = ∫_0^∞ {1/(ht)}{1/(kt)} dt`. Com `{x/h} = ({x} + (⌊x⌋ mod h))/h` (`fract_div_nat`):

**`G_{h,k} = (log 2π − γ + T_h + T_k + U_{h,k})/(hk)`** (`G_hk`), onde

* `T_k = ∫ r_k ρ₁` tem forma fechada (`ATK.GramVasyunin.T`, com somas de cotangente);
* `U_{h,k} = Σ_{n≥1} (n mod h)(n mod k)·(1/n − 1/(n+1))` é série exata de termos `≥ 0`
  (`hasSum_U`), com cota de cauda `Σ_{n>N} … ≤ (h−1)(k−1)/(N+1)` (`U_tail_le`) e `0 ≤ U ≤ (h−1)(k−1)`.

Conferências: `h = 1` devolve `G_um_k` (`U_{1,k} = 0`); `h = k` devolve `G_kk` pela simetria.

A cota de cauda torna cada entrada de Gram computável com erro explícito (base para provas intervalares
de `D_N`). A forma fechada de `U_{h,k}` (somas de cotangente `V(h,k)` de Vasyunin) exige `ψ` em
racionais (teorema de Gauss do digama), que o Mathlib do pino não tem: fica como próximo passo.

Só axiomas padrão. Nada aqui prova HR.
-/

open MeasureTheory Set Filter Topology Real intervalIntegral

namespace ATK.GramVasyuninGeral

open ATK.Conditional.Riemann (rho)
open ATK.GramVasyunin

/-! ## 1. Decomposição -/

theorem rho_mul_decomp {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (t : ℝ) :
    rho h t * rho k t =
      (rho 1 t ^ 2 + rr h t * rho 1 t + rr k t * rho 1 t + rr h t * rr k t) / ((h : ℝ) * k) := by
  have h0 : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [rho_decomp hh t, rho_decomp hk t]
  field_simp
  ring

theorem rr_mul_rr {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (t : ℝ) :
    rr h t * rr k t = (h : ℝ) * k * (rho h t * rho k t) - rho 1 t ^ 2 - rr h t * rho 1 t -
      rr k t * rho 1 t := by
  have h0 : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [rho_mul_decomp hh hk t]
  field_simp
  ring

theorem integrableOn_rho_mul {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    IntegrableOn (fun t => rho h t * rho k t) (Ioi 0) :=
  ATK.GramBaezDuarte.integrable_mul (ATK.GramBaezDuarte.memLp_rho hh)
    (ATK.GramBaezDuarte.memLp_rho hk)

theorem integrableOn_rr_rr {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    IntegrableOn (fun t => rr h t * rr k t) (Ioi 0) := by
  have h1 := integrableOn_rho_mul hh hk
  have h2 := ATK.GramBaezDuarte.integrable_rho_sq (k := 1) le_rfl
  have h3 : IntegrableOn (fun t => (h : ℝ) * k * (rho h t * rho k t) - rho 1 t ^ 2 -
      rr h t * rho 1 t - rr k t * rho 1 t) (Ioi 0) :=
    (((h1.const_mul ((h : ℝ) * k)).sub h2).sub (integrableOn_rr hh)).sub (integrableOn_rr hk)
  exact h3.congr_fun (fun t _ => (rr_mul_rr hh hk t).symm) measurableSet_Ioi

theorem integral_rho1_sq : ∫ t in Ioi (0 : ℝ), rho 1 t ^ 2 =
    Real.log (2 * π) - eulerMascheroniConstant := by
  rw [← ATK.GramExato.integral_Ioi_zero_fr_sq]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => by rw [ATK.GramExato.rho_one])

theorem integral_rr_rho1 (n : ℕ) : ∫ t in Ioi (0 : ℝ), rr (n + 1) t * rho 1 t = T n := by
  rw [integral_rr_Ioc (Nat.succ_pos n), integral_Ioc_rr]

/-! ## 2. `U_{h,k}` por degraus -/

/-- Termo do degrau `n` (`⌊1/t⌋ = n+1`): `w_h w_k (1/(n+1) − 1/(n+2))`. -/
noncomputable def u (h k n : ℕ) : ℝ := w h n * w k n * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))

theorem w_nonneg (k n : ℕ) : 0 ≤ w k n := by unfold w; positivity

theorem w_le {k : ℕ} (hk : 0 < k) (n : ℕ) : w k n ≤ (k : ℝ) - 1 := by
  unfold w
  have : (n + 1) % k ≤ k - 1 := by have := Nat.mod_lt (n + 1) hk; omega
  have h2 : (((n + 1) % k : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
  rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
  exact h2

theorem gap_nonneg (n : ℕ) : 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
  have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem u_nonneg (h k n : ℕ) : 0 ≤ u h k n :=
  mul_nonneg (mul_nonneg (w_nonneg h n) (w_nonneg k n)) (gap_nonneg n)

theorem u_le {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (n : ℕ) :
    u h k n ≤ ((h : ℝ) - 1) * ((k : ℝ) - 1) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
  unfold u
  apply mul_le_mul_of_nonneg_right _ (gap_nonneg n)
  exact mul_le_mul (w_le hh n) (w_le hk n) (w_nonneg k n)
    (by have := w_nonneg h n; have := w_le hh n; linarith)

theorem integral_step_rr (h k n : ℕ) :
    ∫ t in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 1)), rr h t * rr k t = u h k n := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hab : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le hn1 (by linarith)
  rw [intervalIntegral.integral_of_le hab,
    setIntegral_congr_fun measurableSet_Ioc (g := fun _ => w h n * w k n)
      (fun t ht => by rw [rr_on_step h n ht, rr_on_step k n ht]),
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]
  unfold u; ring

theorem intervalIntegrable_rr_rr {h k : ℕ} (hh : 0 < h) (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : IntervalIntegrable (fun t => rr h t * rr k t) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((integrableOn_rr_rr hh hk).mono_set fun _ hx => lt_of_le_of_lt ha hx.1)

theorem integral_partial_rr {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (n : ℕ) :
    ∫ t in (1 / ((n : ℝ) + 1))..1, rr h t * rr k t = ∑ j ∈ Finset.range n, u h k j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have p1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le hn1 (by linarith)
    have p2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hn1]; linarith [n.cast_nonneg (α := ℝ)]
    have e0 : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2) := by push_cast; ring
    rw [e0, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rr_rr hh hk (by positivity) p1)
      (intervalIntegrable_rr_rr hh hk (by positivity) p2),
      integral_step_rr, ih, Finset.sum_range_succ]
    ring

theorem tendsto_integral_partial_rr {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, u h k j) atTop
      (𝓝 (∫ t in Ioc (0 : ℝ) 1, rr h t * rr k t)) := by
  let s : ℕ → Set ℝ := fun n => Ioc (1 / ((n : ℝ) + 1)) 1
  have hmono : Monotone s := by
    intro n n' hnn
    have h' : (n : ℝ) ≤ n' := by exact_mod_cast hnn
    exact Set.Ioc_subset_Ioc_left (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hU : (⋃ n, s n) = Ioc 0 1 := by
    ext x
    simp only [s, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_trans (by positivity) h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
      exact ⟨n, hn, h2⟩
  have hint : IntegrableOn (fun t => rr h t * rr k t) (Ioc 0 1) :=
    (integrableOn_rr_rr hh hk).mono_set Set.Ioc_subset_Ioi_self
  have hlim := tendsto_setIntegral_of_monotone (μ := volume) (f := fun t => rr h t * rr k t)
    (fun n => measurableSet_Ioc) hmono (by rw [hU]; exact hint)
  rw [hU] at hlim
  refine hlim.congr fun n => ?_
  have hb1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  rw [← integral_partial_rr hh hk n, intervalIntegral.integral_of_le hb1]

/-- `U_{h,k}` como série exata. -/
noncomputable def U (h k : ℕ) : ℝ := ∑' n, u h k n

theorem integral_rr_rr {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    ∫ t in Ioi (0 : ℝ), rr h t * rr k t = ∫ t in Ioc (0 : ℝ) 1, rr h t * rr k t := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      ((integrableOn_rr_rr hh hk).mono_set Set.Ioc_subset_Ioi_self)
      ((integrableOn_rr_rr hh hk).mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have : ∫ t in Ioi (1 : ℝ), rr h t * rr k t = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [rr_of_gt_one ht, zero_mul])]
    simp
  rw [this, add_zero]

/-- **`Σ u_n = ∫_0^∞ r_h r_k`.** -/
theorem hasSum_U {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    HasSum (u h k) (∫ t in Ioi (0 : ℝ), rr h t * rr k t) := by
  rw [integral_rr_rr hh hk]
  exact (hasSum_iff_tendsto_nat_of_nonneg (u_nonneg h k) _).mpr (tendsto_integral_partial_rr hh hk)

theorem U_eq {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    U h k = ∫ t in Ioi (0 : ℝ), rr h t * rr k t := (hasSum_U hh hk).tsum_eq

theorem sum_gap (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring

/-- **Cota de cauda**: `U − Σ_{n<N} u_n ≤ (h−1)(k−1)/(N+1)`. -/
theorem U_tail_le {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (N : ℕ) :
    U h k - ∑ j ∈ Finset.range N, u h k j ≤ ((h : ℝ) - 1) * ((k : ℝ) - 1) / ((N : ℝ) + 1) := by
  have hs := hasSum_U hh hk
  have hS : Summable (u h k) := hs.summable
  have hc : 0 ≤ ((h : ℝ) - 1) * ((k : ℝ) - 1) := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have htail : HasSum (fun j => u h k (j + N)) (U h k - ∑ j ∈ Finset.range N, u h k j) :=
    (hasSum_nat_add_iff' N).mpr hS.hasSum
  have hgap : HasSum (fun j : ℕ => 1 / (((j + N : ℕ) : ℝ) + 1) - 1 / (((j + N : ℕ) : ℝ) + 2))
      (1 / ((N : ℝ) + 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => gap_nonneg (j + N))]
    have e : ∀ M : ℕ, ∑ j ∈ Finset.range M, (1 / (((j + N : ℕ) : ℝ) + 1) - 1 / (((j + N : ℕ) : ℝ) + 2)) =
        1 / ((N : ℝ) + 1) - 1 / ((M : ℝ) + N + 1) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
    simp_rw [e]
    have hz : Tendsto (fun M : ℕ => 1 / ((M : ℝ) + N + 1)) atTop (𝓝 0) := by
      have : Tendsto (fun M : ℕ => (M : ℝ) + N + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have h2 := this.inv_tendsto_atTop
      simp only [one_div]; exact h2
    have := (tendsto_const_nhds (x := 1 / ((N : ℝ) + 1))).sub hz
    rwa [sub_zero] at this
  have hle := hasSum_le (fun j => u_le hh hk (j + N)) htail (hgap.mul_left _)
  calc U h k - ∑ j ∈ Finset.range N, u h k j ≤ ((h : ℝ) - 1) * ((k : ℝ) - 1) * (1 / ((N : ℝ) + 1)) := by
        convert hle using 2
    _ = _ := by ring

theorem U_nonneg (h k : ℕ) : 0 ≤ U h k := tsum_nonneg (u_nonneg h k)

theorem U_le {h k : ℕ} (hh : 0 < h) (hk : 0 < k) : U h k ≤ ((h : ℝ) - 1) * ((k : ℝ) - 1) := by
  have := U_tail_le hh hk 0
  simpa using this

theorem sum_le_U {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (N : ℕ) :
    ∑ j ∈ Finset.range N, u h k j ≤ U h k :=
  sum_le_hasSum (Finset.range N) (fun j _ => u_nonneg h k j) (hasSum_U hh hk) |>.trans (U_eq hh hk).ge

/-! ## 3. `G_{h,k}` -/

/-- **`G_{h,k} = (log 2π − γ + T_h + T_k + U_{h,k})/(hk)`** (`h = m+1`, `k = n+1`). -/
theorem G_hk (m n : ℕ) :
    ∫ t in Ioi (0 : ℝ), rho (m + 1) t * rho (n + 1) t =
      ((Real.log (2 * π) - eulerMascheroniConstant) + T m + T n + U (m + 1) (n + 1)) /
        (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
  have hh : 0 < m + 1 := by omega
  have hk : 0 < n + 1 := by omega
  have h2 := ATK.GramBaezDuarte.integrable_rho_sq (k := 1) le_rfl
  have i1 : IntegrableOn (fun t => rho 1 t ^ 2 + rr (m + 1) t * rho 1 t) (Ioi 0) :=
    h2.add (integrableOn_rr hh)
  have i2 : IntegrableOn (fun t => rho 1 t ^ 2 + rr (m + 1) t * rho 1 t + rr (n + 1) t * rho 1 t)
      (Ioi 0) := i1.add (integrableOn_rr hk)
  have e : ∫ t in Ioi (0 : ℝ), rho (m + 1) t * rho (n + 1) t =
      (∫ t in Ioi (0 : ℝ), (rho 1 t ^ 2 + rr (m + 1) t * rho 1 t + rr (n + 1) t * rho 1 t +
        rr (m + 1) t * rr (n + 1) t)) / (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => rho_mul_decomp hh hk t),
      MeasureTheory.integral_div]
  rw [e, integral_add i2 (integrableOn_rr_rr hh hk), integral_add i1 (integrableOn_rr hk),
    integral_add h2 (integrableOn_rr hh), integral_rho1_sq, integral_rr_rho1, integral_rr_rho1,
    ← U_eq hh hk]
  push_cast; ring

/-- Entrada `(i, j)` da matriz de Gram do kernel. -/
theorem G_entry (N : ℕ) (i j : Fin N) :
    ATK.GramBaezDuarte.G N i j =
      ((Real.log (2 * π) - eulerMascheroniConstant) + T i.val + T j.val + U (i.val + 1) (j.val + 1)) /
        (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1)) := by
  unfold ATK.GramBaezDuarte.G
  exact G_hk i.val j.val

theorem U_one_left (k : ℕ) : U 1 k = 0 := by
  simp [U, u, w, Nat.mod_one]

/-- Conferência `h = 1`: devolve `G_um_k`. -/
theorem G_hk_one (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), rho 1 t * rho (n + 1) t =
      ((Real.log (2 * π) - eulerMascheroniConstant) + T n) / ((n : ℝ) + 1) := by
  have := G_hk 0 n
  have hT0 : T 0 = 0 := by unfold T; simp
  rw [show (0 : ℕ) + 1 = 1 from rfl, U_one_left, hT0] at this
  simpa using this

end ATK.GramVasyuninGeral

#print axioms ATK.GramVasyuninGeral.G_hk
#print axioms ATK.GramVasyuninGeral.G_entry
#print axioms ATK.GramVasyuninGeral.U_tail_le
#print axioms ATK.GramVasyuninGeral.G_hk_one

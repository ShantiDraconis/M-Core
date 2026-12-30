import ATK.GramDois
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# ATK-RH — fórmula de Vasyunin para `G_{1,k}`

`G_{1,k} = ∫_0^∞ {1/t}{1/(kt)} dt`, a primeira linha da matriz de Gram de Báez–Duarte, em forma fechada:

**`G_{1,k} = (k+1)/(2k)·(log 2π − γ) − (k−1)/(2k)·log k − π/(2k²)·Σ_{a=1}^{k−1} a·cot(πa/k)`**
(`G_um_k_vasyunin`, `G_zero_entry`), o caso `h = 1` da fórmula de Vasyunin (1995).

Rota:
* `{x/k} = ({x} + (⌊x⌋ mod k))/k` (`fract_div_nat`), logo `ρ₁ρ_k = (ρ₁² + r·ρ₁)/k` e
  `G_{1,k} = (G₁₁ + ∫ r ρ₁)/k` (`G1k_eq`), com `r(t) = ⌊1/t⌋ mod k`.
* Degraus `(1/(n+2), 1/(n+1)]`: `∫ r ρ₁ = ((n+1) mod k)·(log(n+2) − log(n+1) − 1/(n+2))`
  (`integral_step`, `integral_partial`).
* Blocos de `k` degraus telescopam (`block`, `S_eq`): parte logarítmica em fatoriais, parte harmônica em
  `B_i(M) = Σ_{m<M} 1/(km+i)`; pesos separados em parte simétrica (soma harmônica `H_{kM}`) e
  antissimétrica (`B_i − B_{k−i}`) (`harm_decomp`).
* Limites: Stirling (`Stirling.tendsto_stirlingSeq_sqrt_pi`), `H_n − log n → γ`, e a série de
  Mittag-Leffler da cotangente do Mathlib (`tendsto_logDeriv_euler_cot_sub`) em forma real:
  `Σ_{m≥0} (1/(m+x) − 1/(m+1−x)) = π cot πx` (`tendsto_sum_pair`).
* `Σ_{a=1}^{k−1} cot(πa/k) = 0` (`sum_cot_zero`).

Conferência: `k = 2` devolve `G₁₂ = ¾(log 2π − γ) − ¼ log 2` (`G_um_dois'`, igual a `ATK.GramDois.G_um_dois`);
com `escala`, `G_{d,dk} = G_{1,k}/d` (`G_d_dk`).

Só axiomas padrão. Nada aqui prova HR.
-/

open MeasureTheory Set Filter Topology Real intervalIntegral

namespace ATK.GramVasyunin

open ATK.Conditional.Riemann (rho)
open ATK.BaezDuarteVetorB (fr fr_on_step)
open ATK.GramExato (rho_one)

/-! ## 1. `{x/k} = ({x} + (⌊x⌋ mod k))/k` -/

theorem fract_div_nat (x : ℝ) {k : ℕ} (hk : 0 < k) :
    Int.fract (x / k) = (Int.fract x + ((⌊x⌋ % (k : ℤ) : ℤ) : ℝ)) / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  have e1 := Int.mul_ediv_add_emod ⌊x⌋ (k : ℤ)
  have e2 := Int.floor_add_fract x
  have m0 : (0 : ℤ) ≤ ⌊x⌋ % (k : ℤ) := Int.emod_nonneg _ hkz.ne'
  have m1 : ⌊x⌋ % (k : ℤ) ≤ (k : ℤ) - 1 := by have := Int.emod_lt_of_pos ⌊x⌋ hkz; omega
  have m0r : (0 : ℝ) ≤ ((⌊x⌋ % (k : ℤ) : ℤ) : ℝ) := by exact_mod_cast m0
  have m1r : ((⌊x⌋ % (k : ℤ) : ℤ) : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast m1
  have f0 := Int.fract_nonneg x
  have f1 := Int.fract_lt_one x
  rw [Int.fract_eq_iff]
  refine ⟨by positivity, ?_, ⟨⌊x⌋ / (k : ℤ), ?_⟩⟩
  · rw [div_lt_one hk0]; linarith
  · have e1r : ((⌊x⌋ : ℤ) : ℝ) = (k : ℝ) * ((⌊x⌋ / (k : ℤ) : ℤ) : ℝ) + ((⌊x⌋ % (k : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast e1.symm
    field_simp
    linarith

/-- O resto `⌊1/t⌋ mod k`. -/
noncomputable def rr (k : ℕ) (t : ℝ) : ℝ := ((⌊1 / t⌋ % (k : ℤ) : ℤ) : ℝ)

theorem rho_decomp {k : ℕ} (hk : 0 < k) (t : ℝ) : rho k t = (rho 1 t + rr k t) / k := by
  have : rho k t = Int.fract ((1 / t) / k) := by
    unfold rho; congr 1
    rcases eq_or_ne t 0 with h | h
    · simp [h]
    · field_simp
  rw [this, fract_div_nat _ hk, rho_one]
  rfl

theorem rr_mul_rho_one {k : ℕ} (hk : 0 < k) (t : ℝ) :
    rr k t * rho 1 t = k * (rho 1 t * rho k t) - rho 1 t ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [rho_decomp hk t]; field_simp; ring

theorem integrableOn_rr {k : ℕ} (hk : 0 < k) :
    IntegrableOn (fun t => rr k t * rho 1 t) (Ioi 0) := by
  have h1 : IntegrableOn (fun t => rho 1 t * rho k t) (Ioi 0) :=
    ATK.GramBaezDuarte.integrable_mul (ATK.GramBaezDuarte.memLp_rho le_rfl)
      (ATK.GramBaezDuarte.memLp_rho hk)
  have h2 := ATK.GramBaezDuarte.integrable_rho_sq (k := 1) le_rfl
  have h3 : IntegrableOn (fun t => (k : ℝ) * (rho 1 t * rho k t) - rho 1 t ^ 2) (Ioi 0) :=
    (h1.const_mul (k : ℝ)).sub h2
  exact h3.congr_fun (fun t _ => (rr_mul_rho_one hk t).symm) measurableSet_Ioi

/-- `G_{1,k} = (G₁₁ + ∫ rr ρ₁)/k`. -/
theorem G1k_eq {k : ℕ} (hk : 0 < k) :
    ∫ t in Ioi (0 : ℝ), rho 1 t * rho k t =
      ((Real.log (2 * π) - eulerMascheroniConstant) + ∫ t in Ioi (0 : ℝ), rr k t * rho 1 t) / k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 : IntegrableOn (fun t => rho 1 t * rho k t) (Ioi 0) :=
    ATK.GramBaezDuarte.integrable_mul (ATK.GramBaezDuarte.memLp_rho le_rfl)
      (ATK.GramBaezDuarte.memLp_rho hk)
  have h2 := ATK.GramBaezDuarte.integrable_rho_sq (k := 1) le_rfl
  have e : ∫ t in Ioi (0 : ℝ), rr k t * rho 1 t =
      k * (∫ t in Ioi (0 : ℝ), rho 1 t * rho k t) - ∫ t in Ioi (0 : ℝ), rho 1 t ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => rr_mul_rho_one hk t),
      integral_sub (h1.const_mul _) h2, MeasureTheory.integral_const_mul]
  have e2 : ∫ t in Ioi (0 : ℝ), rho 1 t ^ 2 = Real.log (2 * π) - eulerMascheroniConstant := by
    rw [← ATK.GramExato.integral_Ioi_zero_fr_sq]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => by rw [rho_one])
  rw [e, e2]; field_simp; ring

/-! ## 2. Degraus -/

theorem rr_of_gt_one {k : ℕ} {t : ℝ} (ht : 1 < t) : rr k t = 0 := by
  have ht0 : 0 < t := by linarith
  have : ⌊1 / t⌋ = 0 := by
    rw [Int.floor_eq_iff]; constructor
    · simp; positivity
    · rw [div_lt_iff₀ ht0]; simp; linarith
  rw [rr, this]; simp

theorem integral_rr_Ioc {k : ℕ} (hk : 0 < k) :
    ∫ t in Ioi (0 : ℝ), rr k t * rho 1 t = ∫ t in Ioc (0 : ℝ) 1, rr k t * rho 1 t := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      ((integrableOn_rr hk).mono_set Set.Ioc_subset_Ioi_self)
      ((integrableOn_rr hk).mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have : ∫ t in Ioi (1 : ℝ), rr k t * rho 1 t = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [rr_of_gt_one ht, zero_mul])]
    simp
  rw [this, add_zero]

/-- Peso do degrau `n`: `(n+1) mod k`. -/
noncomputable def w (k n : ℕ) : ℝ := (((n + 1) % k : ℕ) : ℝ)

/-- `f(n) = log(n+2) − log(n+1) − 1/(n+2)` = `∫` de `ρ₁` no degrau `n`. -/
noncomputable def f (n : ℕ) : ℝ := Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)

theorem rr_on_step (k n : ℕ) {t : ℝ} (ht : t ∈ Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    rr k t = w k n := by
  obtain ⟨h1, h2⟩ := ht
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have ht0 : 0 < t := lt_trans (by positivity) h1
  have hA : (n : ℝ) + 1 ≤ 1 / t := by
    rw [one_div, le_inv_comm₀ hn1 ht0]; simpa [one_div] using h2
  have hB : 1 / t < (n : ℝ) + 2 := by
    rw [one_div, inv_lt_comm₀ ht0 hn2]; simpa [one_div] using h1
  have hf : ⌊1 / t⌋ = ((n + 1 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  unfold rr w
  rw [hf]
  push_cast
  rfl

theorem integral_step (k n : ℕ) :
    ∫ t in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 1)), rr k t * rho 1 t = w k n * f n := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hab : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le hn1 (by linarith)
  have ha : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  rw [intervalIntegral.integral_of_le hab,
    setIntegral_congr_fun measurableSet_Ioc (g := fun t => w k n * (t⁻¹ - ((n : ℝ) + 1)))
      (fun t ht => by rw [rr_on_step k n ht, rho_one, fr_on_step n ht]),
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
  congr 1
  have hpos : ∀ x ∈ uIcc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)), 0 < x := by
    intro x hx; rw [uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
  have hderiv : ∀ x ∈ uIcc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)),
      HasDerivAt (fun x => Real.log x - ((n : ℝ) + 1) * x) (x⁻¹ - ((n : ℝ) + 1)) x := by
    intro x hx
    have := (Real.hasDerivAt_log (hpos x hx).ne').sub ((hasDerivAt_id x).const_mul ((n : ℝ) + 1))
    simp only [id, mul_one] at this
    exact this
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹ - ((n : ℝ) + 1))
      (uIcc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :=
    (continuousOn_inv₀.mono fun x hx => (hpos x hx).ne').sub continuousOn_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have e1 : Real.log (1 / ((n : ℝ) + 1)) = -Real.log ((n : ℝ) + 1) := by rw [one_div, Real.log_inv]
  have e2 : Real.log (1 / ((n : ℝ) + 2)) = -Real.log ((n : ℝ) + 2) := by rw [one_div, Real.log_inv]
  rw [e1, e2]; unfold f; field_simp; ring

theorem intervalIntegrable_rr {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => rr k t * rho 1 t) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((integrableOn_rr hk).mono_set fun _ hx => lt_of_le_of_lt ha hx.1)

/-- **`∫_{1/(n+1)}^1 rr ρ₁ = Σ_{j<n} w_j f_j`.** -/
theorem integral_partial {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∫ t in (1 / ((n : ℝ) + 1))..1, rr k t * rho 1 t = ∑ j ∈ Finset.range n, w k j * f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have p1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le hn1 (by linarith)
    have p2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hn1]; linarith [n.cast_nonneg (α := ℝ)]
    have e0 : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2) := by push_cast; ring
    rw [e0, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rr hk (by positivity) p1) (intervalIntegrable_rr hk (by positivity) p2),
      integral_step, ih, Finset.sum_range_succ]
    ring


/-! ## 3. A série de cotangente em forma real -/

theorem ofReal_mem_integerComplement {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    (x : ℂ) ∈ Complex.integerComplement := by
  rintro ⟨m, hm⟩
  have hx : (m : ℝ) = x := by exact_mod_cast hm
  have a : (0 : ℤ) < m := by exact_mod_cast (hx ▸ h0 : (0 : ℝ) < m)
  have b : m < (1 : ℤ) := by exact_mod_cast (hx ▸ h1 : (m : ℝ) < 1)
  omega

theorem tendsto_cotTerm_real {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Tendsto (fun M : ℕ => ∑ j ∈ Finset.range M, (1 / (x - ((j : ℝ) + 1)) + 1 / (x + ((j : ℝ) + 1))))
      atTop (𝓝 (π * Real.cot (π * x) - 1 / x)) := by
  have hC := tendsto_logDeriv_euler_cot_sub (ofReal_mem_integerComplement h0 h1)
  have hR := (Complex.continuous_re.tendsto _).comp hC
  have e1 : ∀ M : ℕ, (Complex.re ∘ fun n => ∑ j ∈ Finset.range n, cotTerm (x : ℂ) j) M =
      ∑ j ∈ Finset.range M, (1 / (x - ((j : ℝ) + 1)) + 1 / (x + ((j : ℝ) + 1))) := by
    intro M
    simp only [Function.comp, cotTerm]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (1 / ((x : ℂ) - ((j : ℂ) + 1)) + 1 / ((x : ℂ) + ((j : ℂ) + 1))) =
        ((1 / (x - ((j : ℝ) + 1)) + 1 / (x + ((j : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have e2 : (↑π * Complex.cot (↑π * (x : ℂ)) - 1 / (x : ℂ)).re = π * Real.cot (π * x) - 1 / x := by
    have : (↑π * Complex.cot (↑π * (x : ℂ)) - 1 / (x : ℂ)) = ((π * Real.cot (π * x) - 1 / x : ℝ) : ℂ) := by
      push_cast [Complex.ofReal_cot]; ring
    rw [this, Complex.ofReal_re]
  rw [e2] at hR
  exact hR.congr e1

/-- `Σ_{m<M} (1/(m+x) − 1/(m+1−x))` em termos dos termos de cotangente. -/
theorem sum_pair_eq {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 / ((m : ℝ) + x) - 1 / ((m : ℝ) + 1 - x)) =
      1 / x + ∑ j ∈ Finset.range M, (1 / (x - ((j : ℝ) + 1)) + 1 / (x + ((j : ℝ) + 1))) -
        1 / (x + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hM : (0 : ℝ) ≤ M := M.cast_nonneg
    have a1 : (M : ℝ) + x ≠ 0 := by positivity
    have a2 : (M : ℝ) + 1 - x ≠ 0 := by linarith
    have a3 : x - ((M : ℝ) + 1) ≠ 0 := by linarith
    have a4 : x + ((M : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- **`Σ_{m≥0} (1/(m+x) − 1/(m+1−x)) = π cot πx`** para `0 < x < 1`. -/
theorem tendsto_sum_pair {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (1 / ((m : ℝ) + x) - 1 / ((m : ℝ) + 1 - x)))
      atTop (𝓝 (π * Real.cot (π * x))) := by
  have hT := tendsto_cotTerm_real h0 h1
  have hz : Tendsto (fun M : ℕ => 1 / (x + M)) atTop (𝓝 0) := by
    have : Tendsto (fun M : ℕ => x + (M : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop
    have h := this.inv_tendsto_atTop
    simp only [one_div]
    exact h
  have := (tendsto_const_nhds (x := 1 / x)).add hT |>.sub hz
  rw [show 1 / x + (π * Real.cot (π * x) - 1 / x) - 0 = π * Real.cot (π * x) by ring] at this
  exact this.congr fun M => (sum_pair_eq h0 h1 M).symm


/-! ## 4. Identidades finitas por blocos -/

theorem sum_blocks (k M : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k * M), g j = ∑ m ∈ Finset.range M, ∑ r ∈ Finset.range k, g (k * m + r) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem telesc (L : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range n, ((r : ℝ) + 1) * (L (r + 2) - L (r + 1)) =
      n * L (n + 1) - ∑ r ∈ Finset.range n, L (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast; ring

theorem w_block_lt (n M r : ℕ) (hr : r < n) : w (n + 1) ((n + 1) * M + r) = (r : ℝ) + 1 := by
  unfold w
  rw [show (n + 1) * M + r + 1 = (r + 1) + (n + 1) * M by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
  push_cast; ring

theorem w_block_last (n M : ℕ) : w (n + 1) ((n + 1) * M + n) = 0 := by
  unfold w
  rw [show (n + 1) * M + n + 1 = (n + 1) * (M + 1) by ring, Nat.mul_mod_right]
  simp

theorem block (n M : ℕ) :
    ∑ r ∈ Finset.range (n + 1), w (n + 1) ((n + 1) * M + r) * f ((n + 1) * M + r) =
      n * Real.log (((n : ℝ) + 1) * M + n + 1) -
        ∑ r ∈ Finset.range n, Real.log (((n : ℝ) + 1) * M + r + 1) -
        ∑ r ∈ Finset.range n, ((r : ℝ) + 1) / (((n : ℝ) + 1) * M + r + 2) := by
  set a : ℝ := ((n : ℝ) + 1) * M with ha
  rw [Finset.sum_range_succ, w_block_last, zero_mul, add_zero]
  have key : ∀ r ∈ Finset.range n, w (n + 1) ((n + 1) * M + r) * f ((n + 1) * M + r) =
      ((r : ℝ) + 1) * ((fun i : ℕ => Real.log (a + i)) (r + 2) -
        (fun i : ℕ => Real.log (a + i)) (r + 1)) - ((r : ℝ) + 1) / (a + r + 2) := by
    intro r hr
    rw [w_block_lt n M r (Finset.mem_range.mp hr)]
    have e : (((n + 1) * M + r : ℕ) : ℝ) = a + r := by rw [ha]; push_cast; ring
    unfold f; rw [e]
    push_cast
    simp only [← add_assoc]
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, telesc (fun i : ℕ => Real.log (a + i)) n]
  push_cast
  simp only [← add_assoc]

theorem log_factorial (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ j ∈ Finset.range N, Real.log ((j : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos N).ne'), ih, Finset.sum_range_succ]
    push_cast; ring

/-- `B_i(M) = Σ_{m<M} 1/(k m + i)`, `k = n+1`. -/
noncomputable def B (n i M : ℕ) : ℝ := ∑ m ∈ Finset.range M, 1 / (((n : ℝ) + 1) * m + i)

theorem S_eq (n M : ℕ) :
    ∑ j ∈ Finset.range ((n + 1) * M), w (n + 1) j * f j =
      ((n : ℝ) + 1) * (M * Real.log ((n : ℝ) + 1) + Real.log (M.factorial : ℝ)) -
        Real.log (((n + 1) * M).factorial : ℝ) -
        ∑ r ∈ Finset.range n, ((r : ℝ) + 1) * B n (r + 2) M := by
  rw [sum_blocks, Finset.sum_congr rfl fun m _ => block n m, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  have hH : ∑ m ∈ Finset.range M, ∑ r ∈ Finset.range n, ((r : ℝ) + 1) / (((n : ℝ) + 1) * m + r + 2) =
      ∑ r ∈ Finset.range n, ((r : ℝ) + 1) * B n (r + 2) M := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold B; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast; rw [mul_one_div]; congr 1; ring
  have hL : ∑ m ∈ Finset.range M, ∑ r ∈ Finset.range n, Real.log (((n : ℝ) + 1) * m + r + 1) =
      Real.log (((n + 1) * M).factorial : ℝ) -
        ∑ m ∈ Finset.range M, Real.log (((n : ℝ) + 1) * m + n + 1) := by
    rw [log_factorial, sum_blocks, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_range_succ]; push_cast; ring_nf
  have hF : ∑ m ∈ Finset.range M, Real.log (((n : ℝ) + 1) * m + n + 1) =
      M * Real.log ((n : ℝ) + 1) + Real.log (M.factorial : ℝ) := by
    rw [log_factorial, show (M : ℝ) * Real.log ((n : ℝ) + 1) =
      ∑ m ∈ Finset.range M, Real.log ((n : ℝ) + 1) by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show ((n : ℝ) + 1) * m + n + 1 = ((n : ℝ) + 1) * ((m : ℝ) + 1) by ring,
      Real.log_mul (by positivity) (by positivity)]
  rw [hH, hL, hF]
  have : ∑ m ∈ Finset.range M, (n : ℝ) * Real.log (((n : ℝ) + 1) * m + n + 1) =
      n * (M * Real.log ((n : ℝ) + 1) + Real.log (M.factorial : ℝ)) := by
    rw [← Finset.mul_sum, hF]
  rw [this]; ring


/-! ## 5. Decomposição simétrica/antissimétrica dos pesos -/

theorem B_tot (n M : ℕ) :
    ∑ s ∈ Finset.range (n + 1), B n (s + 1) M = (harmonic ((n + 1) * M) : ℝ) := by
  unfold B
  rw [Finset.sum_comm, harmonic]
  push_cast
  rw [sum_blocks (n + 1) M (fun i => ((i : ℝ) + 1)⁻¹)]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => ?_
  push_cast; rw [one_div]; congr 1; ring

theorem B_last (n M : ℕ) : B n (n + 1) M = (harmonic M : ℝ) / ((n : ℝ) + 1) := by
  unfold B
  rw [harmonic]; push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show ((n : ℝ) + 1) * m + ((n : ℝ) + 1) = ((n : ℝ) + 1) * ((m : ℝ) + 1) by ring]
  field_simp

theorem harm_decomp (n M : ℕ) :
    ∑ r ∈ Finset.range n, ((r : ℝ) + 1) * B n (r + 2) M =
      1 / 2 * ∑ s ∈ Finset.range n, (((s : ℝ) + 1 - ((n : ℝ) + 1) / 2) * (B n (s + 1) M - B n (n - s) M)) +
        (((n : ℝ) + 1) / 2 - 1) * (harmonic ((n + 1) * M) : ℝ) + 1 / 2 * (harmonic M : ℝ) := by
  set c : ℕ → ℝ := fun s => (s : ℝ) + 1 - ((n : ℝ) + 1) / 2 with hc
  have h1 : ∑ r ∈ Finset.range n, ((r : ℝ) + 1) * B n (r + 2) M =
      ∑ s ∈ Finset.range n, (s : ℝ) * B n (s + 1) M + n * B n (n + 1) M := by
    rw [← Finset.sum_range_succ (fun s : ℕ => (s : ℝ) * B n (s + 1) M), Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast; rfl
  have hS : ∑ s ∈ Finset.range n, (s : ℝ) * B n (s + 1) M =
      ∑ s ∈ Finset.range n, c s * B n (s + 1) M +
        (((n : ℝ) + 1) / 2 - 1) * ∑ s ∈ Finset.range n, B n (s + 1) M := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]; ring
  have hR : ∑ s ∈ Finset.range n, c s * B n (n - s) M = -∑ s ∈ Finset.range n, c s * B n (s + 1) M := by
    rw [← Finset.sum_range_reflect (fun s => c s * B n (s + 1) M) n, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn := Finset.mem_range.mp hj
    have e1 : n - 1 - j + 1 = n - j := by omega
    have e2 : ((n - 1 - j : ℕ) : ℝ) = n - 1 - j := by
      have h : (n - 1 - j) + j + 1 = n := by omega
      have h' := congrArg (fun z : ℕ => (z : ℝ)) h
      push_cast at h'
      linarith
    simp only [e1, hc, e2]
    ring
  have hP : ∑ s ∈ Finset.range n, c s * (B n (s + 1) M - B n (n - s) M) =
      2 * ∑ s ∈ Finset.range n, c s * B n (s + 1) M := by
    simp only [mul_sub, Finset.sum_sub_distrib, hR]; ring
  have hT : ∑ s ∈ Finset.range n, B n (s + 1) M = (harmonic ((n + 1) * M) : ℝ) - B n (n + 1) M := by
    rw [← B_tot, Finset.sum_range_succ]; ring
  rw [h1, hS, hT, hP, B_last]
  field_simp
  ring


/-! ## 6. O limite -/

theorem log_fact_stirling {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N.factorial : ℝ) = Real.log (Stirling.stirlingSeq N) +
      1 / 2 * (Real.log 2 + Real.log N) + N * (Real.log N - 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Stirling.log_stirlingSeq_formula, Real.log_div hN0.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_mul two_ne_zero hN0.ne']
  ring

/-- Diferença `B_{s+1} − B_{n−s}` como soma de pares, `x = (s+1)/(n+1)`. -/
theorem B_diff (n s M : ℕ) (hs : s < n) :
    B n (s + 1) M - B n (n - s) M = 1 / ((n : ℝ) + 1) *
      ∑ m ∈ Finset.range M, (1 / ((m : ℝ) + ((s : ℝ) + 1) / ((n : ℝ) + 1)) -
        1 / ((m : ℝ) + 1 - ((s : ℝ) + 1) / ((n : ℝ) + 1))) := by
  have hc : ((n - s : ℕ) : ℝ) = n - s := by rw [Nat.cast_sub hs.le]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsn : (s : ℝ) < n := by exact_mod_cast hs
  unfold B
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_sub, one_div_mul_one_div, one_div_mul_one_div]
  congr 2
  · push_cast; field_simp
  · rw [hc]; field_simp; ring

theorem tendsto_B_diff (n s : ℕ) (hs : s < n) :
    Tendsto (fun M => B n (s + 1) M - B n (n - s) M) atTop
      (𝓝 (1 / ((n : ℝ) + 1) * (π * Real.cot (π * (((s : ℝ) + 1) / ((n : ℝ) + 1)))))) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsn : (s : ℝ) < n := by exact_mod_cast hs
  have h0 : 0 < ((s : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
  have h1 : ((s : ℝ) + 1) / ((n : ℝ) + 1) < 1 := by rw [div_lt_one hn]; linarith
  exact ((tendsto_sum_pair h0 h1).const_mul _).congr fun M => (B_diff n s M hs).symm

/-- O valor de `∫_0^1 rr ρ₁` (`k = n+1`). -/
noncomputable def T (n : ℕ) : ℝ :=
  (n : ℝ) / 2 * (Real.log (2 * π) - eulerMascheroniConstant - Real.log ((n : ℝ) + 1)) -
    π / (2 * ((n : ℝ) + 1)) * ∑ s ∈ Finset.range n,
      ((s : ℝ) + 1 - ((n : ℝ) + 1) / 2) * Real.cot (π * (((s : ℝ) + 1) / ((n : ℝ) + 1)))

theorem tendsto_S (n : ℕ) :
    Tendsto (fun M => ∑ j ∈ Finset.range ((n + 1) * M), w (n + 1) j * f j) atTop (𝓝 (T n)) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hkM : Tendsto (fun M : ℕ => (n + 1) * M) atTop atTop :=
    Filter.tendsto_atTop_mono (fun M => by show M ≤ (n + 1) * M; nlinarith) tendsto_id
  have hS : Tendsto (fun N : ℕ => Real.log (Stirling.stirlingSeq N)) atTop (𝓝 (Real.log (√π))) :=
    ((Real.continuousAt_log (by positivity)).tendsto).comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have hH := Real.tendsto_harmonic_sub_log
  have hHk : Tendsto (fun M : ℕ => (harmonic ((n + 1) * M) : ℝ) - Real.log (((n + 1) * M : ℕ) : ℝ))
      atTop (𝓝 eulerMascheroniConstant) := hH.comp hkM
  have hD : Tendsto (fun M => ∑ s ∈ Finset.range n,
      ((s : ℝ) + 1 - ((n : ℝ) + 1) / 2) * (B n (s + 1) M - B n (n - s) M)) atTop
      (𝓝 (∑ s ∈ Finset.range n, ((s : ℝ) + 1 - ((n : ℝ) + 1) / 2) *
        (1 / ((n : ℝ) + 1) * (π * Real.cot (π * (((s : ℝ) + 1) / ((n : ℝ) + 1))))))) :=
    tendsto_finsetSum _ fun s hs => (tendsto_B_diff n s (Finset.mem_range.mp hs)).const_mul _
  have hlim := ((((((hS.const_mul ((n : ℝ) + 1)).sub (hS.comp hkM)).add
    (tendsto_const_nhds (x := (n : ℝ) / 2 * Real.log 2 - (n : ℝ) / 2 * Real.log ((n : ℝ) + 1)))).sub
    (hD.const_mul (1 / 2))).sub (hHk.const_mul (((n : ℝ) + 1) / 2 - 1))).sub (hH.const_mul (1 / 2)))
  have hval : ((n : ℝ) + 1) * Real.log (√π) - Real.log (√π) +
      ((n : ℝ) / 2 * Real.log 2 - (n : ℝ) / 2 * Real.log ((n : ℝ) + 1)) -
      1 / 2 * (∑ s ∈ Finset.range n, ((s : ℝ) + 1 - ((n : ℝ) + 1) / 2) *
        (1 / ((n : ℝ) + 1) * (π * Real.cot (π * (((s : ℝ) + 1) / ((n : ℝ) + 1)))))) -
      (((n : ℝ) + 1) / 2 - 1) * eulerMascheroniConstant - 1 / 2 * eulerMascheroniConstant = T n := by
    unfold T
    rw [Real.log_sqrt Real.pi_pos.le, ATK.GamaCotas.log_two_pi, Finset.mul_sum, Finset.mul_sum]
    have : ∀ s ∈ Finset.range n, 1 / 2 * (((s : ℝ) + 1 - ((n : ℝ) + 1) / 2) *
        (1 / ((n : ℝ) + 1) * (π * Real.cot (π * (((s : ℝ) + 1) / ((n : ℝ) + 1)))))) =
        π / (2 * ((n : ℝ) + 1)) * (((s : ℝ) + 1 - ((n : ℝ) + 1) / 2) *
          Real.cot (π * (((s : ℝ) + 1) / ((n : ℝ) + 1)))) := fun s _ => by field_simp
    rw [Finset.sum_congr rfl this]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hkM1 : 1 ≤ (n + 1) * M := by nlinarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [Function.comp]
  rw [S_eq, harm_decomp, log_fact_stirling hM, log_fact_stirling hkM1]
  push_cast
  rw [Real.log_mul hn.ne' hM0.ne']
  ring


/-! ## 7. `G_{1,k}` -/

theorem integral_Ioc_rr (n : ℕ) : ∫ t in Ioc (0 : ℝ) 1, rr (n + 1) t * rho 1 t = T n := by
  have hk : 0 < n + 1 := Nat.succ_pos n
  let s : ℕ → Set ℝ := fun M => Ioc (1 / ((((n + 1) * M : ℕ) : ℝ) + 1)) 1
  have hmono : Monotone s := by
    intro M M' h
    have hM : (((n + 1) * M : ℕ) : ℝ) ≤ (((n + 1) * M' : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left _ h
    exact Set.Ioc_subset_Ioc_left (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hU : (⋃ M, s M) = Ioc 0 1 := by
    ext x
    simp only [s, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · rintro ⟨M, h1, h2⟩
      exact ⟨lt_trans (by positivity) h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt h1
      refine ⟨M, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hM, h2⟩
      have : (M : ℝ) ≤ (((n + 1) * M : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left M hk
      linarith
  have hint : IntegrableOn (fun t => rr (n + 1) t * rho 1 t) (Ioc 0 1) :=
    (integrableOn_rr hk).mono_set Set.Ioc_subset_Ioi_self
  have hlim := tendsto_setIntegral_of_monotone (μ := volume) (f := fun t => rr (n + 1) t * rho 1 t)
    (fun M => measurableSet_Ioc) hmono (by rw [hU]; exact hint)
  rw [hU] at hlim
  have hlim2 : Tendsto (fun M : ℕ => ∫ t in s M, rr (n + 1) t * rho 1 t) atTop (𝓝 (T n)) := by
    refine (tendsto_S n).congr fun M => ?_
    have hb1 : 1 / ((((n + 1) * M : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) ((n + 1) * M)]
    rw [← integral_partial hk ((n + 1) * M), intervalIntegral.integral_of_le hb1]
  exact tendsto_nhds_unique hlim hlim2

/-- **`G_{1,k} = (log 2π − γ + T)/k`**, `k = n+1`. -/
theorem G_um_k (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), rho 1 t * rho (n + 1) t =
      ((Real.log (2 * π) - eulerMascheroniConstant) + T n) / ((n : ℝ) + 1) := by
  rw [G1k_eq (Nat.succ_pos n), integral_rr_Ioc (Nat.succ_pos n), integral_Ioc_rr]
  push_cast; ring

/-- `Σ_{a=1}^{k−1} cot(πa/k) = 0`. -/
theorem sum_cot_zero (n : ℕ) :
    ∑ s ∈ Finset.range n, Real.cot (π * (((s : ℝ) + 1) / ((n : ℝ) + 1))) = 0 := by
  have hR := Finset.sum_range_reflect (fun s => Real.cot (π * (((s : ℝ) + 1) / ((n : ℝ) + 1)))) n
  have hneg : ∑ j ∈ Finset.range n, Real.cot (π * ((((n - 1 - j : ℕ) : ℝ) + 1) / ((n : ℝ) + 1))) =
      -∑ j ∈ Finset.range n, Real.cot (π * (((j : ℝ) + 1) / ((n : ℝ) + 1))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn := Finset.mem_range.mp hj
    have e2 : ((n - 1 - j : ℕ) : ℝ) = n - 1 - j := by
      have h : (n - 1 - j) + j + 1 = n := by omega
      have h' := congrArg (fun z : ℕ => (z : ℝ)) h
      push_cast at h'
      linarith
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [e2, show π * (((n : ℝ) - 1 - j + 1) / ((n : ℝ) + 1)) = π - π * (((j : ℝ) + 1) / ((n : ℝ) + 1)) by
      field_simp; ring]
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]
  have h := hR.symm.trans hneg
  linarith

/-- **Fórmula de Vasyunin para `G_{1,k}`** (`k = n+1`):
`G_{1,k} = (k+1)/(2k)·(log 2π − γ) − (k−1)/(2k)·log k − π/(2k²)·Σ_{a=1}^{k−1} a·cot(πa/k)`. -/
theorem G_um_k_vasyunin (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), rho 1 t * rho (n + 1) t =
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) * (Real.log (2 * π) - eulerMascheroniConstant) -
        (n : ℝ) / (2 * ((n : ℝ) + 1)) * Real.log ((n : ℝ) + 1) -
        π / (2 * ((n : ℝ) + 1) ^ 2) * ∑ s ∈ Finset.range n,
          ((s : ℝ) + 1) * Real.cot (π * (((s : ℝ) + 1) / ((n : ℝ) + 1))) := by
  rw [G_um_k]
  unfold T
  have hsplit : ∑ s ∈ Finset.range n, ((s : ℝ) + 1 - ((n : ℝ) + 1) / 2) *
      Real.cot (π * (((s : ℝ) + 1) / ((n : ℝ) + 1))) =
      ∑ s ∈ Finset.range n, ((s : ℝ) + 1) * Real.cot (π * (((s : ℝ) + 1) / ((n : ℝ) + 1))) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_cot_zero, mul_zero, sub_zero]
  rw [hsplit]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp
  ring

/-- Entrada `(0, j)` da matriz de Gram do kernel. -/
theorem G_zero_entry (N : ℕ) (h0 : 0 < N) (j : Fin N) :
    ATK.GramBaezDuarte.G N ⟨0, h0⟩ j =
      ((j.val : ℝ) + 2) / (2 * ((j.val : ℝ) + 1)) * (Real.log (2 * π) - eulerMascheroniConstant) -
        (j.val : ℝ) / (2 * ((j.val : ℝ) + 1)) * Real.log ((j.val : ℝ) + 1) -
        π / (2 * ((j.val : ℝ) + 1) ^ 2) * ∑ s ∈ Finset.range j.val,
          ((s : ℝ) + 1) * Real.cot (π * (((s : ℝ) + 1) / ((j.val : ℝ) + 1))) := by
  unfold ATK.GramBaezDuarte.G
  exact G_um_k_vasyunin j.val

/-- Conferência com `ATK.GramDois.G_um_dois` (`k = 2`). -/
theorem G_um_dois' :
    ∫ t in Ioi (0 : ℝ), rho 1 t * rho 2 t =
      3 / 4 * (Real.log (2 * π) - eulerMascheroniConstant) - 1 / 4 * Real.log 2 := by
  have h := G_um_k_vasyunin 1
  have hc : Real.cot (π * (((0 : ℕ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 1)) = 0 := by
    rw [Real.cot_eq_cos_div_sin]; norm_num
  simp only [Finset.sum_range_one] at h
  norm_num at h hc
  rw [h, show π * (1 / 2) = π / 2 by ring, hc]
  ring

/-- `G_{d,dk} = G_{1,k}/d`. -/
theorem G_d_dk (d n : ℕ) (hd : 1 ≤ d) :
    ∫ t in Ioi (0 : ℝ), rho d t * rho (d * (n + 1)) t =
      (d : ℝ)⁻¹ * (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) * (Real.log (2 * π) - eulerMascheroniConstant) -
        (n : ℝ) / (2 * ((n : ℝ) + 1)) * Real.log ((n : ℝ) + 1) -
        π / (2 * ((n : ℝ) + 1) ^ 2) * ∑ s ∈ Finset.range n,
          ((s : ℝ) + 1) * Real.cot (π * (((s : ℝ) + 1) / ((n : ℝ) + 1)))) := by
  have := ATK.GramExato.escala d 1 (n + 1) hd
  rw [mul_one] at this
  rw [this, G_um_k_vasyunin]

end ATK.GramVasyunin

#print axioms ATK.GramVasyunin.G_um_k_vasyunin
#print axioms ATK.GramVasyunin.G_zero_entry
#print axioms ATK.GramVasyunin.G_um_dois'
#print axioms ATK.GramVasyunin.G_d_dk

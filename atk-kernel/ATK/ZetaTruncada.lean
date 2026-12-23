import ATK.ZetaStrip
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Forma truncada de ζ na faixa (somação de Abel em cada `[n, n+1]`)

Para `Re s > 0`, `s ≠ 1` e `N ≥ 1`:

`ζ(s) = Σ_{m=1}^{N} m^{-s} + N^{1-s}/(s-1) - s ∫_N^∞ {u} u^{-s-1} du`  (`zeta_truncada`)

e a cota `‖ζ(s)‖ ≤ Σ_{m ≤ N} m^{-σ} + N^{1-σ}/‖s-1‖ + ‖s‖ N^{-σ}/σ` (`norm_zeta_truncada_le`).
É o primeiro passo para trocar as cotas lineares em `|t|` de `ATK.ZetaRegiao` por cotas em
`log |t|` (escolhendo `N ≈ |t|`), que é o que a região de de la Vallée Poussin exige.
-/

open Complex Set MeasureTheory Filter Topology intervalIntegral
open scoped Interval

namespace ATK.ZetaTruncada

open ATK.ZetaStrip

/-- Integrando de `H`. -/
noncomputable def G (s : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ (-s - 1) * ((Int.fract u : ℝ) : ℂ)

/-- Valor da integral num bloco `[n, n+1]`. -/
noncomputable def P (s : ℂ) (n : ℕ) : ℂ :=
  (((n : ℂ) + 1) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) +
    (n : ℂ) * (((n : ℂ) + 1) ^ (-s) - (n : ℂ) ^ (-s)) / s

theorem cpow_mul_self {u : ℝ} (hu : 0 < u) (s : ℂ) :
    (u : ℂ) ^ (-s - 1) * (u : ℂ) = (u : ℂ) ^ (-s) := by
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [Complex.cpow_sub _ _ hu', Complex.cpow_one, div_mul_cancel₀ _ hu']

theorem bloco {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in (n : ℝ)..(n + 1), G s u = P s n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ n + 1 := by linarith
  have h0 : (0 : ℝ) ∉ [[(n : ℝ), (n : ℝ) + 1]] := by
    rw [Set.uIcc_of_le hle]; intro h; linarith [h.1]
  -- troca `{u}` por `u - n` no interior do bloco
  have hcongr : ∫ u in (n : ℝ)..(n + 1), G s u =
      ∫ u in (n : ℝ)..(n + 1), ((u : ℂ) ^ (-s) - (n : ℂ) * (u : ℂ) ^ (-s - 1)) := by
    rw [integral_of_le hle, integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 < u := lt_trans hn0 hu.1
    have hf : Int.fract u = u - n := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [hu.1], by linarith [hu.2], ⟨n, by push_cast; ring⟩⟩
    simp only [G, hf]
    push_cast
    rw [mul_sub, cpow_mul_self hu0, mul_comm ((u : ℂ) ^ (-s - 1))]
  have hi1 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume (n : ℝ) (n + 1) :=
    intervalIntegrable_cpow (Or.inr h0)
  have hi2 : IntervalIntegrable (fun u : ℝ => (n : ℂ) * (u : ℂ) ^ (-s - 1)) volume (n : ℝ) (n + 1) :=
    (intervalIntegrable_cpow (Or.inr h0)).const_mul _
  rw [hcongr, integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    integral_cpow (Or.inr ⟨by intro h; apply hs1; linear_combination -h, h0⟩),
    integral_cpow (Or.inr ⟨by intro h; apply hs0; linear_combination -h, h0⟩)]
  have e1 : -s + 1 = 1 - s := by ring
  have e2 : -s - 1 + 1 = -s := by ring
  rw [e1, e2, P]
  push_cast
  have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

theorem intervalIntegrable_G {s : ℂ} (hs : 0 < s.re) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (G s) volume a b := by
  have hI := integrableOn_cpow_mul_fract hs
  refine ⟨hI.mono_set ?_, hI.mono_set ?_⟩ <;>
    exact fun u hu => lt_of_le_of_lt (by assumption) hu.1

/-- A integral em `[1, N]` é a soma dos blocos. -/
theorem integral_ate {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ∀ N : ℕ, 1 ≤ N → ∫ u in (1 : ℝ)..N, G s u = ∑ n ∈ Finset.Ico 1 N, P s n := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [Finset.sum_Ico_succ_top hN, ← ih, ← bloco hs0 hs1 hN, Nat.cast_succ,
      integral_add_adjacent_intervals (intervalIntegrable_G hs le_rfl hN1)
        (intervalIntegrable_G hs hN1 (by linarith))]

theorem cpow_one_sub {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (1 - s) = (x : ℂ) * (x : ℂ) ^ (-s) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [sub_eq_add_neg, Complex.cpow_add _ _ hx', Complex.cpow_one]

/-- Telescópio de Abel. -/
theorem soma_P {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∀ N : ℕ, 1 ≤ N → s * ∑ n ∈ Finset.Ico 1 N, P s n =
      s * (((N : ℂ) ^ (1 - s) - 1) / (1 - s)) + (N : ℂ) ^ (1 - s) -
        ∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s) := by
  have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (0 : ℝ) < N + 1 := by linarith
    rw [Finset.sum_Ico_succ_top hN, Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    have a1 := cpow_one_sub hN0 s
    have a2 := cpow_one_sub hN1 s
    push_cast at a1 a2 ⊢
    rw [P, a1, a2]
    field_simp
    ring

/-- **Forma truncada de ζ**. -/
theorem zeta_truncada {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    riemannZeta s = ∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * ∫ u in Ioi (N : ℝ), G s u := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hs'' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hH := H_eq_zeta hs hs1
  have hsplit : H s = (∫ u in (1 : ℝ)..N, G s u) + ∫ u in Ioi (N : ℝ), G s u := by
    rw [H_eq_integral, integral_of_le hN1, ← Ioc_union_Ioi_eq_Ioi hN1,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((integrableOn_cpow_mul_fract hs).mono_set (Ioc_subset_Ioi_self))
        ((integrableOn_cpow_mul_fract hs).mono_set (Ioi_subset_Ioi hN1))]
    rfl
  have hz : riemannZeta s = s / (s - 1) - s * H s := by
    rw [hH]; field_simp; ring
  rw [hz, hsplit, mul_add, integral_ate hs hs1 N hN, soma_P hs0 hs1 N hN]
  field_simp
  ring

/-- Cota da cauda: `‖∫_N^∞ G‖ ≤ N^{-σ}/σ`. -/
theorem norm_cauda_le {s : ℂ} (hs : 0 < s.re) {N : ℝ} (hN : 1 ≤ N) :
    ‖∫ u in Ioi N, G s u‖ ≤ N ^ (-s.re) / s.re := by
  have hN0 : 0 < N := by linarith
  have hb := integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) hN0
  refine (MeasureTheory.norm_integral_le_of_norm_le hb ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hu0 : 0 < u := lt_trans hN0 hu
    rw [G, norm_mul, norm_cpow_eq_rpow_re_of_pos hu0]
    have hF : ‖((Int.fract u : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    have : (-s - 1).re = -s.re - 1 := by simp
    rw [this]
    calc u ^ (-s.re - 1) * ‖((Int.fract u : ℝ) : ℂ)‖ ≤ u ^ (-s.re - 1) * 1 :=
          mul_le_mul_of_nonneg_left hF (Real.rpow_nonneg hu0.le _)
      _ = u ^ (-s.re - 1) := mul_one _
  · rw [integral_Ioi_rpow_of_lt (by linarith) hN0]
    have : -s.re - 1 + 1 = -s.re := by ring
    rw [this]; field_simp

/-- **Cota pela forma truncada**. -/
theorem norm_zeta_truncada_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖riemannZeta s‖ ≤ ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s.re) +
      (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ + ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  rw [zeta_truncada hs hs1 hN]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_))
    have hm0 : (0 : ℝ) < m := by
      have := (Finset.mem_Icc.mp hm).1; exact_mod_cast this
    have := norm_cpow_eq_rpow_re_of_pos hm0 (-s)
    push_cast at this; rw [this]; simp
  · rw [norm_div]
    have := norm_cpow_eq_rpow_re_of_pos hN0 (1 - s)
    push_cast at this; rw [this]; simp
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_cauda_le hs hN1) (norm_nonneg _)

/-- `x^{1−σ} ≤ e` para `1 ≤ x ≤ N` e `σ ≥ 1 − 1/log N`. -/
theorem rpow_le_e {N x σ : ℝ} (hN : 1 < N) (hx : 1 ≤ x) (hxN : x ≤ N)
    (hσ : 1 - 1 / Real.log N ≤ σ) : x ^ (1 - σ) ≤ Real.exp 1 := by
  have hlog : 0 < Real.log N := Real.log_pos hN
  rcases le_or_gt (1 - σ) 0 with h | h
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hx h).trans (by linarith [Real.add_one_le_exp 1])
  · calc x ^ (1 - σ) ≤ N ^ (1 - σ) := Real.rpow_le_rpow (by linarith) hxN h.le
      _ = Real.exp ((1 - σ) * Real.log N) := by
          rw [Real.rpow_def_of_pos (by linarith), mul_comm]
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have : 1 - σ ≤ 1 / Real.log N := by linarith
          calc (1 - σ) * Real.log N ≤ 1 / Real.log N * Real.log N :=
                mul_le_mul_of_nonneg_right this hlog.le
            _ = 1 := by field_simp

/-- Soma harmônica em `Icc 1 N`. -/
theorem soma_inv_le (N : ℕ) : ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  have e : ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) := by
    rw [harmonic, Finset.range_eq_Ico]
    push_cast
    clear h
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Ico_succ_top (Nat.zero_le _), ih, Finset.sum_Icc_succ_top (by omega)]
      push_cast; simp [one_div]
  rw [← e]; exact h

/-- **Cota logarítmica de ζ perto de `Re s = 1`**: para `N ≥ 2`, `1 ≤ |t| ≤ N`,
`max(1/2, 1 − 1/log N) ≤ σ ≤ 2`, vale `‖ζ(σ + it)‖ ≤ e·(6 + log N)`. -/
theorem norm_zeta_log {s : ℂ} {N : ℕ} (hN : 2 ≤ N) (hσ0 : 1 / 2 ≤ s.re) (hσ2 : s.re ≤ 2)
    (hσ : 1 - 1 / Real.log N ≤ s.re) (ht : 1 ≤ |s.im|) (htN : |s.im| ≤ N) :
    ‖riemannZeta s‖ ≤ Real.exp 1 * (6 + Real.log N) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    rintro rfl; norm_num at ht
  have hE := Real.exp_pos 1
  refine (norm_zeta_truncada_le hs0 hs1 (by omega : 1 ≤ N)).trans ?_
  -- soma
  have h1 : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s.re) ≤ Real.exp 1 * (1 + Real.log N) := by
    calc ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s.re)
        ≤ ∑ m ∈ Finset.Icc 1 N, Real.exp 1 * (1 / (m : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          have hmN : (m : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hm).2
          have hm0 : (0 : ℝ) < m := by linarith
          have e : (m : ℝ) ^ (-s.re) = (m : ℝ) ^ (1 - s.re) * (1 / (m : ℝ)) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hm0]; ring_nf
          rw [e]
          exact mul_le_mul_of_nonneg_right (rpow_le_e hN1 hm1 hmN hσ) (by positivity)
      _ = Real.exp 1 * ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ Real.exp 1 * (1 + Real.log N) := mul_le_mul_of_nonneg_left (soma_inv_le N) hE.le
  -- termo de fronteira
  have hNe : (N : ℝ) ^ (1 - s.re) ≤ Real.exp 1 := rpow_le_e hN1 hN1.le le_rfl hσ
  have hs1n : 1 ≤ ‖s - 1‖ := by
    refine ht.trans ?_
    have := Complex.abs_im_le_norm (s - 1); simpa using this
  have h2 : (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ ≤ Real.exp 1 :=
    (div_le_self (by positivity) hs1n).trans hNe
  -- cauda
  have hns : ‖s‖ ≤ 2 + N := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos hs0]; linarith
  have hNs : (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (1 - s.re) / N := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN0]; ring_nf
  have h3 : ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) ≤ 4 * Real.exp 1 := by
    rw [hNs]
    calc ‖s‖ * ((N : ℝ) ^ (1 - s.re) / N / s.re)
        ≤ (2 + N) * (Real.exp 1 / N / (1 / 2)) := by
          apply mul_le_mul hns _ (by positivity) (by positivity)
          apply div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hNe hN0.le)
            (by norm_num) hσ0
      _ = 2 * Real.exp 1 * ((2 + N) / N) := by field_simp
      _ ≤ 2 * Real.exp 1 * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
          rw [div_le_iff₀ hN0]; linarith
      _ = 4 * Real.exp 1 := by ring
  nlinarith

end ATK.ZetaTruncada

#print axioms ATK.ZetaTruncada.bloco
#print axioms ATK.ZetaTruncada.zeta_truncada
#print axioms ATK.ZetaTruncada.norm_zeta_truncada_le
#print axioms ATK.ZetaTruncada.norm_zeta_log

import ATK.DLVP.Base
import ATK.DLVP.Landau
import ATK.ZetaTruncada


/-!
# Região de de la Vallée Poussin para ζ (prova direta no pino 4.35)

`regiao_dlvp`: existe `c > 0` com `ζ(s) ≠ 0` para `s ≠ 1` e `Re s ≥ 1 − c / log(|Im s| + 3)`.

Cadeia: `ATK.DLVP.Base` (3–4–1 da série de Λ, cota do polo) + `ATK.DLVP.Landau` (lema de Landau
com Borel–Carathéodory da Mathlib) + `ATK.ZetaTruncada.norm_zeta_truncada_le` (cota de ζ em
`Re s > 0`) + `zeta_inf` (`‖ζ‖ ≥ 1/K` em `Re s = 9/8`, pela série de Möbius).

* `F_esfera`: `‖F w‖ ≤ 24 K (|t|+3)² ‖F(9/8+it)‖` na esfera de raio `1/2`, `F = (s−1)ζ`.
* `cota_local`: `Re(−ζ′/ζ(σ+it)) ≤ B log(|t|+3)`, e `≤ B log(|t|+3) − 1/(σ−β)` com um zero `β+it`.
* `regiao_alta`: `|Im s| ≥ 1`, combinando 3–4–1 em `σ = 1 + 4(1−β)`.
* `regiao_baixa`: `|Im s| ≤ 1`, por compacidade.

O `c` é existencial (não explícito): sai de `B` (de `Kmu`) e da constante do polo.
-/

open Complex Metric Set Filter Topology ArithmeticFunction LSeries DirichletCharacter
open scoped ArithmeticFunction.Moebius

namespace ATK.DLVP

/-- `F(s) = (s−1) ζ(s)`, inteira. -/
noncomputable abbrev F : ℂ → ℂ := LFunctionTrivChar₁ 1

theorem trivChar_one : LFunctionTrivChar 1 = riemannZeta := by
  unfold LFunctionTrivChar; exact LFunction_modOne_eq

theorem F_apply {s : ℂ} (hs : s ≠ 1) : F s = (s - 1) * riemannZeta s := by
  rw [F, LFunctionTrivChar₁, Function.update_of_ne hs, trivChar_one]

theorem F_diff : Differentiable ℂ F := differentiable_LFunctionTrivChar₁ 1

theorem F_one_ne : F 1 ≠ 0 := LFunctionTrivChar₁_apply_one_ne_zero 1

/-- Zeros de `F` são zeros de `ζ` diferentes de `1`, com `Re < 1`. -/
theorem F_zero {ρ : ℂ} (h : F ρ = 0) : ρ ≠ 1 ∧ riemannZeta ρ = 0 ∧ ρ.re < 1 := by
  have h1 : ρ ≠ 1 := by rintro rfl; exact F_one_ne h
  rw [F_apply h1] at h
  have h2 : riemannZeta ρ = 0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h1)
  refine ⟨h1, h2, ?_⟩
  by_contra hc; push Not at hc
  exact riemannZeta_ne_zero_of_one_le_re hc h2

/-- Constante de Möbius em `Re s = 9/8`. -/
noncomputable def Kmu : ℝ := ∑' n, ‖term (fun n => (μ n : ℂ)) ((9 / 8 : ℝ) : ℂ) n‖

theorem summ_mu : Summable fun n => ‖term (fun n => (μ n : ℂ)) ((9 / 8 : ℝ) : ℂ) n‖ :=
  (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num)).norm

theorem Kmu_ge_one : 1 ≤ Kmu := by
  have := summ_mu.le_tsum 1 (fun _ _ => norm_nonneg _)
  refine le_trans (le_of_eq ?_) this
  rw [norm_term_eq]; simp

/-- `‖ζ(s)‖ ≥ 1/K` em `Re s = 9/8`. -/
theorem zeta_inf {s : ℂ} (hs : s.re = 9 / 8) : 1 / Kmu ≤ ‖riemannZeta s‖ := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  have h := LSeries_zeta_mul_Lseries_moebius hs1
  rw [LSeries_zeta_eq_riemannZeta hs1] at h
  have hL : ‖LSeries (fun n => (μ n : ℂ)) s‖ ≤ Kmu := by
    have hsm : Summable fun n => ‖term (fun n => (μ n : ℂ)) s n‖ := by
      refine summ_mu.congr fun n => ?_
      rw [norm_term_eq, norm_term_eq, hs]; norm_num
    refine (norm_tsum_le_tsum_norm hsm).trans (le_of_eq (tsum_congr fun n => ?_))
    rw [norm_term_eq, norm_term_eq, hs]; norm_num
  have hK : 0 < Kmu := by linarith [Kmu_ge_one]
  have hz : ‖riemannZeta s‖ * ‖LSeries (fun n => (μ n : ℂ)) s‖ = 1 := by
    rw [← norm_mul, h, norm_one]
  rw [div_le_iff₀ hK]
  nlinarith [norm_nonneg (riemannZeta s), norm_nonneg (LSeries (fun n => (μ n : ℂ)) s)]


/-- Centro do disco de Landau na altura `t`. -/
noncomputable def c0 (t : ℝ) : ℂ := ((9 / 8 : ℝ) : ℂ) + t * I

theorem c0_re (t : ℝ) : (c0 t).re = 9 / 8 := by simp [c0]
theorem c0_im (t : ℝ) : (c0 t).im = t := by simp [c0]

/-- Cota de `F` na esfera de raio `1/2` em torno de `9/8 + it`, relativa ao centro. -/
theorem F_esfera {t : ℝ} (ht : 1 ≤ |t|) :
    ∀ w ∈ sphere (c0 t) (1 / 2), ‖F w‖ ≤ (24 * Kmu * (|t| + 3) ^ 2) * ‖F (c0 t)‖ := by
  intro w hw
  rw [mem_sphere, dist_eq_norm] at hw
  have hre : |w.re - 9 / 8| ≤ 1 / 2 := by
    have := Complex.abs_re_le_norm (w - c0 t); rw [hw] at this; simpa [c0_re] using this
  have him : |w.im - t| ≤ 1 / 2 := by
    have := Complex.abs_im_le_norm (w - c0 t); rw [hw] at this; simpa [c0_im] using this
  have hσ : 5 / 8 ≤ w.re := by linarith [(abs_le.mp hre).1]
  have hwim : 1 / 2 ≤ |w.im| := by
    cases abs_cases t <;> cases abs_cases w.im <;> linarith [abs_le.mp him]
  have hw1 : w ≠ 1 := by rintro rfl; norm_num at hwim
  have hn1 : 1 / 2 ≤ ‖w - 1‖ := hwim.trans (by simpa using Complex.abs_im_le_norm (w - 1))
  have hc0n : ‖c0 t‖ ≤ 9 / 8 + |t| := by
    refine (norm_add_le _ _).trans ?_; simp
  have hn1' : ‖w - 1‖ ≤ |t| + 1 := by
    have : ‖w - 1‖ ≤ ‖w - c0 t‖ + ‖c0 t - 1‖ := by
      have := norm_add_le (w - c0 t) (c0 t - 1); simpa using this
    have h2 : ‖c0 t - 1‖ ≤ 1 / 8 + |t| := by
      rw [show c0 t - 1 = ((1 / 8 : ℝ) : ℂ) + t * I by simp [c0]; ring]
      refine (norm_add_le _ _).trans ?_; simp
    linarith
  have hwn : ‖w‖ ≤ |t| + 2 := by
    have : ‖w‖ ≤ ‖w - c0 t‖ + ‖c0 t‖ := by
      have := norm_add_le (w - c0 t) (c0 t); simpa using this
    linarith
  have hz := ATK.ZetaTruncada.norm_zeta_truncada_le (by linarith : 0 < w.re) hw1 (le_refl 1)
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, one_div] at hz
  have hz2 : ‖riemannZeta w‖ ≤ 3 * (|t| + 3) := by
    have a1 : (‖w - 1‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have a2 : ‖w‖ * (w.re)⁻¹ ≤ (|t| + 2) * (8 / 5) := by
      refine mul_le_mul hwn ?_ (by positivity) (by positivity)
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [abs_nonneg t]
  have hF : ‖F w‖ ≤ 3 * (|t| + 3) ^ 2 := by
    rw [F_apply hw1, norm_mul]
    calc ‖w - 1‖ * ‖riemannZeta w‖ ≤ (|t| + 1) * (3 * (|t| + 3)) :=
          mul_le_mul hn1' hz2 (norm_nonneg _) (by positivity)
      _ ≤ 3 * (|t| + 3) ^ 2 := by nlinarith [abs_nonneg t]
  have hc01 : c0 t ≠ 1 := by intro h; have := congrArg Complex.re h; simp [c0] at this; norm_num at this
  have hF0 : 1 / (8 * Kmu) ≤ ‖F (c0 t)‖ := by
    rw [F_apply hc01, norm_mul]
    have h1 : 1 / 8 ≤ ‖c0 t - 1‖ := by
      have := Complex.abs_re_le_norm (c0 t - 1)
      have e : (c0 t - 1).re = 1 / 8 := by simp [c0]; norm_num
      rw [e] at this; norm_num at this; linarith
    have h2 := zeta_inf (c0_re t)
    have hK : 0 < Kmu := by linarith [Kmu_ge_one]
    calc 1 / (8 * Kmu) = (1 / 8) * (1 / Kmu) := by field_simp
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  have hK : 0 < Kmu := by linarith [Kmu_ge_one]
  calc ‖F w‖ ≤ 3 * (|t| + 3) ^ 2 := hF
    _ = (24 * Kmu * (|t| + 3) ^ 2) * (1 / (8 * Kmu)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hF0 (by positivity)


theorem log_tres : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

theorem L_ge (t : ℝ) : 1 ≤ Real.log (|t| + 3) :=
  log_tres.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))

/-- Parte real de `d/(z−ρ)` é `≥ 0` quando `Re ρ < Re z`. -/
theorem re_termo_nonneg (d : ℕ) {z ρ : ℂ} (h : ρ.re < z.re) : 0 ≤ ((d : ℂ) / (z - ρ)).re := by
  rw [div_eq_mul_inv, show (d : ℂ) = ((d : ℝ) : ℂ) by simp, Complex.re_ofReal_mul, Complex.inv_re]
  refine mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by simp; linarith) (Complex.normSq_nonneg _))

/-- **Cotas locais de `−Re ζ′/ζ`** em `1 ≤ σ ≤ 5/4`, `|t| ≥ 1`: livre, e com um zero
`β + it`, `β ≥ 7/8`, retido. -/
theorem cota_local : ∃ B : ℝ, 0 < B ∧ ∀ σ t : ℝ, 1 ≤ |t| → 1 ≤ σ → σ ≤ 5 / 4 →
    (-deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)).re ≤
        B * Real.log (|t| + 3) ∧
      ∀ β : ℝ, 7 / 8 ≤ β → riemannZeta ((β : ℂ) + t * I) = 0 →
        (-deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)).re ≤
          B * Real.log (|t| + 3) - 1 / (σ - β) := by
  have hK : 1 ≤ Kmu := Kmu_ge_one
  have hl : 0 ≤ Real.log (24 * Kmu) := Real.log_nonneg (by linarith)
  refine ⟨96 * Real.log (24 * Kmu) + 193, by positivity, fun σ t ht hσ1 hσ2 => ?_⟩
  set z : ℂ := (σ : ℂ) + t * I
  set L := Real.log (|t| + 3)
  have hL := L_ge t
  set M := 24 * Kmu * (|t| + 3) ^ 2
  have hM1 : 1 < M := by
    have : (16 : ℝ) ≤ (|t| + 3) ^ 2 := by nlinarith [abs_nonneg t]
    simp only [M]; nlinarith
  have hc0F : F (c0 t) ≠ 0 := by
    intro h; obtain ⟨-, -, h3⟩ := F_zero h; rw [c0_re] at h3; norm_num at h3
  obtain ⟨S, d, hS, hSall, hland⟩ := landau F_diff hc0F (by norm_num : (0 : ℝ) < 1 / 2) hM1
    (F_esfera ht)
  have hz1 : z ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [z] at this; simp [this] at ht; linarith
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hζz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hzre]; exact hσ1)
  have hFz : F z ≠ 0 := by rw [F_apply hz1]; exact mul_ne_zero (sub_ne_zero.mpr hz1) hζz
  have hzc : ‖z - c0 t‖ ≤ 1 / 2 / 4 := by
    rw [show z - c0 t = ((σ - 9 / 8 : ℝ) : ℂ) by simp [z, c0], Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hD := hland z hzc hFz
  -- `log M ≤ ...`
  have hlogM : Real.log M = Real.log (24 * Kmu) + 2 * L := by
    simp only [M, L]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hbound : 48 * Real.log M / (1 / 2) + 1 ≤ (96 * Real.log (24 * Kmu) + 193) * L := by
    rw [hlogM]; nlinarith
  -- decomposição
  have hdec := logDeriv_decomp hz1 hζz
  have hFF : -deriv F z / F z = -(deriv F z / F z - ∑ ρ ∈ S, (d ρ : ℂ) / (z - ρ)) -
      ∑ ρ ∈ S, (d ρ : ℂ) / (z - ρ) := by ring
  have hre1 : (1 / (z - 1)).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))]
    refine ht.trans ?_
    have := Complex.abs_im_le_norm (z - 1); simpa [hzim] using this
  have hpos : ∀ ρ ∈ S, 0 ≤ ((d ρ : ℂ) / (z - ρ)).re := fun ρ hρ =>
    re_termo_nonneg _ (by rw [hzre]; linarith [(F_zero (hS ρ hρ).2.1).2.2])
  have hsumre : (∑ ρ ∈ S, (d ρ : ℂ) / (z - ρ)).re = ∑ ρ ∈ S, ((d ρ : ℂ) / (z - ρ)).re :=
    Complex.re_sum _ _
  have hmain : (-deriv riemannZeta z / riemannZeta z).re ≤
      48 * Real.log M / (1 / 2) + 1 - ∑ ρ ∈ S, ((d ρ : ℂ) / (z - ρ)).re := by
    rw [hdec, Complex.add_re, hFF, Complex.sub_re, Complex.neg_re, hsumre]
    have := (abs_le.mp (Complex.abs_re_le_norm
      (deriv F z / F z - ∑ ρ ∈ S, (d ρ : ℂ) / (z - ρ)))).1
    linarith
  refine ⟨?_, fun β hβ hζβ => ?_⟩
  · have := Finset.sum_nonneg hpos
    linarith
  · set ρ0 : ℂ := (β : ℂ) + t * I
    have hF0 : F ρ0 = 0 := by
      have h1 : ρ0 ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp [ρ0] at this; simp [this] at ht; linarith
      rw [F_apply h1, hζβ, mul_zero]
    have hβ1 : β < 1 := by have := (F_zero hF0).2.2; simpa [ρ0] using this
    have hρS : ρ0 ∈ S := hSall ρ0 (by
      rw [mem_closedBall, dist_eq_norm, show ρ0 - c0 t = ((β - 9 / 8 : ℝ) : ℂ) by
        simp [ρ0, c0], Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith) hF0
    have hsub : z - ρ0 = ((σ - β : ℝ) : ℂ) := by simp [z, ρ0]
    have hσβ : 0 < σ - β := by linarith
    have hterm : 1 / (σ - β) ≤ ((d ρ0 : ℂ) / (z - ρ0)).re := by
      rw [hsub, show (d ρ0 : ℂ) = ((d ρ0 : ℝ) : ℂ) by simp, ← Complex.ofReal_div, Complex.ofReal_re]
      have hd : (1 : ℝ) ≤ d ρ0 := by exact_mod_cast (hS ρ0 hρS).2.2
      exact div_le_div_of_nonneg_right hd hσβ.le
    have := Finset.single_le_sum hpos hρS
    linarith


/-- Ponte entre a série de `Λ` e `−ζ′/ζ` em `Re s > 1`. -/
theorem L_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s := by
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

/-- **Região de de la Vallée Poussin para `|Im s| ≥ 1`**: existe `c > 0` com
`ζ(s) ≠ 0` sempre que `Re s ≥ 1 − c / log(|Im s| + 3)`. -/
theorem regiao_alta : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 ≤ |s.im| →
    1 - c / Real.log (|s.im| + 3) ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨C, hC⟩ := polo
  obtain ⟨B, hB, hloc⟩ := cota_local
  set C' := max C 0
  set c : ℝ := min (1 / 16) (1 / (40 * (3 * C' + 6 * B + 1)))
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hden : 0 < 3 * C' + 6 * B + 1 := by positivity
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c, hc0, fun s ht hs hζ => ?_⟩
  set t := s.im
  set β := s.re
  set L := Real.log (|t| + 3)
  have hL := L_ge t
  have hβ1 : β < 1 := by
    by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζ
  set δ := 1 - β
  have hδ0 : 0 < δ := by simp [δ]; linarith
  have hδc : δ ≤ c / L := by simp only [δ]; linarith
  have hδ16 : δ ≤ 1 / 16 := hδc.trans ((div_le_self hc0.le hL).trans (min_le_left _ _))
  set σ := 1 + 4 * δ
  have hseq : s = (β : ℂ) + t * I := by apply Complex.ext <;> simp [β, t]
  -- 3–4–1
  have h341 := tres_quatro_um (σ := σ) (by simp [σ]; linarith) t
  rw [L_eq (by simp [σ]; linarith), L_eq (by simp [σ]; linarith),
    L_eq (by simp [σ]; linarith)] at h341
  -- polo
  have hp := hC σ (by simp [σ]; linarith) (by simp [σ]; linarith)
  have hp' : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (4 * δ) + C' := by
    have : σ - 1 = 4 * δ := by simp [σ]
    rw [this] at hp; linarith [le_max_left C 0]
  -- zero retido
  have hz := (hloc σ t ht (by simp [σ]; linarith) (by simp [σ]; linarith)).2 β
    (by simp [β, δ] at hδ16 ⊢; linarith) (by rw [← hseq]; exact hζ)
  have hσβ : σ - β = 5 * δ := by simp [σ, δ]; ring
  rw [hσβ] at hz
  -- altura 2t
  have h2t : 1 ≤ |2 * t| := by rw [abs_mul]; norm_num; linarith
  have hz2 := (hloc σ (2 * t) h2t (by simp [σ]; linarith) (by simp [σ]; linarith)).1
  have hL2 : Real.log (|2 * t| + 3) ≤ 2 * L := by
    rw [abs_mul, abs_two, ← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    norm_num; nlinarith [abs_nonneg t]
  have e2 : (σ : ℂ) + 2 * t * I = (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [← e2] at hz2
  -- combinação: 1/(20δ) ≤ (3C' + 6B) L
  have hcomb : 1 / (20 * δ) ≤ (3 * C' + 6 * B) * L := by
    have h4 : 4 * (1 / (5 * δ)) - 3 * (1 / (4 * δ)) = 1 / (20 * δ) := by
      field_simp; ring
    have hBL2 : B * Real.log (|2 * t| + 3) ≤ 2 * B * L := by nlinarith
    nlinarith
  have hc2 : c ≤ 1 / (40 * (3 * C' + 6 * B + 1)) := min_le_right _ _
  have : L / (20 * c) ≤ 1 / (20 * δ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < L)).mp hδc
    nlinarith
  have hLc : 2 * (3 * C' + 6 * B + 1) * L ≤ L / (20 * c) := by
    rw [le_div_iff₀ (by positivity)]
    have : c * (40 * (3 * C' + 6 * B + 1)) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hc2; linarith
    nlinarith
  nlinarith


/-- Faixa uniforme para `|Im s| ≤ 1`, por compacidade de `[1/2,1] × [−1,1]`. -/
theorem regiao_baixa : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, s ≠ 1 → |s.im| ≤ 1 → 1 - δ ≤ s.re →
    riemannZeta s ≠ 0 := by
  set K : Set ℂ := Icc (1 / 2 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  set Z : Set ℂ := {z ∈ K | F z = 0}
  have hZ : IsCompact Z := hK.inter_right (isClosed_eq F_diff.continuous continuous_const)
  have key : ∀ δ : ℝ, δ ≤ 1 / 2 → (∀ z ∈ Z, z.re < 1 - δ) → ∀ s : ℂ, s ≠ 1 → |s.im| ≤ 1 →
      1 - δ ≤ s.re → riemannZeta s ≠ 0 := by
    intro δ hδ hZδ s hs1 hsim hsre hζ
    rcases le_or_gt 1 s.re with h1 | h1
    · exact riemannZeta_ne_zero_of_one_le_re h1 hζ
    have hsK : s ∈ K := Complex.mem_reProdIm.2
      ⟨Set.mem_Icc.2 ⟨by linarith, h1.le⟩, Set.mem_Icc.2 (abs_le.mp hsim)⟩
    have hF : F s = 0 := by rw [F_apply hs1, hζ, mul_zero]
    exact (hZδ s ⟨hsK, hF⟩).not_ge hsre
  rcases Z.eq_empty_or_nonempty with hZe | hZne
  · exact ⟨1 / 2, by norm_num, key (1 / 2) le_rfl (by simp [hZe])⟩
  obtain ⟨z₀, hz₀Z, hmax⟩ := hZ.exists_isMaxOn hZne continuous_re.continuousOn
  have hz₀ : z₀.re < 1 := (F_zero hz₀Z.2).2.2
  refine ⟨min (1 / 2) ((1 - z₀.re) / 2), lt_min (by norm_num) (by linarith),
    key _ (min_le_left _ _) fun z hz => ?_⟩
  have := hmax hz
  have : min (1 / 2) ((1 - z₀.re) / 2) ≤ (1 - z₀.re) / 2 := min_le_right _ _
  simp only [Set.mem_ofPred_eq] at *
  linarith

/-- **Região de de la Vallée Poussin** (prova direta no pino 4.35): existe `c > 0` tal que
`ζ(s) ≠ 0` para `s ≠ 1` com `Re s ≥ 1 − c / log(|Im s| + 3)`. -/
theorem regiao_dlvp : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 →
    1 - c / Real.log (|s.im| + 3) ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨c₁, hc₁, h₁⟩ := regiao_alta
  obtain ⟨δ, hδ, h₂⟩ := regiao_baixa
  refine ⟨min c₁ δ, lt_min hc₁ hδ, fun s hs1 hs => ?_⟩
  have hL := L_ge s.im
  have hLpos : 0 < Real.log (|s.im| + 3) := by linarith
  rcases le_or_gt 1 |s.im| with ht | ht
  · refine h₁ s ht (le_trans ?_ hs)
    gcongr; exact min_le_left _ _
  · refine h₂ s hs1 ht.le (le_trans ?_ hs)
    have : min c₁ δ / Real.log (|s.im| + 3) ≤ δ :=
      (div_le_self (lt_min hc₁ hδ).le hL).trans (min_le_right _ _)
    linarith

end ATK.DLVP

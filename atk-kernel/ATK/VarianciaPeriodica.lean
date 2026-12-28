import ATK.CovarianciaPeriodica
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Variância periódica da cauda da linha #984

Continuação de `ATK.CovarianciaPeriodica`. Para coeficientes `c_d` (no uso, os de
`RH.dampedMobius316`) e um período comum `L` de `1, …, N`:

* `V_eq`: a variância centrada `V_N = (1/L) Σ_{k<L} (Σ_{d≤N} c_d F_d(k))²` é exatamente
  `Σ_{d,e≤N} c_d c_e (gcd(d,e)² − 1)/(12 d e)`;
* `V_le_S`: com `|c_d| ≤ 1`, `V_N ≤ S_N/12`, onde `S_N = Σ_{d,e≤N} gcd(d,e)²/(d e)`;
* `S_le`: `S_N ≤ Σ_{g≤N} (Σ_{a≤N/g} 1/a)²`;
* `S_le_oito`: `S_N ≤ 8N`, por `H_m ≤ 1 + log m`, `(1 + log x)² ≤ 4√x` e `Σ_{g≤N} 1/√g ≤ 2√N`;
* `V_le_linear`: `V_N ≤ (2/3) N`.

O texto do R101 (`periodic_bound.md`) dá `V_N ≤ (5/12) N` por comparação com a integral
`N ∫_0^1 (1 − log x)² dx = 5N`; aqui a constante é `2/3`, com prova só elementar. Nada disso fecha
a janela `H_N < k < K_N`.
-/

open Finset Real

namespace ATK.VarianciaPeriodica
open ATK.CovarianciaPeriodica


/-- `Σ_{a=1}^{m} 1/a ≤ 1 + log m` para `m ≥ 1`, por `1/a ≤ log a − log (a−1)`. -/
theorem harm_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ a ∈ Icc 1 m, (1:ℝ) / a ≤ 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have key : (1:ℝ) / ((m+1 : ℕ) : ℝ) ≤ Real.log ((m+1 : ℕ) : ℝ) - Real.log m := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h := Real.one_sub_inv_le_log_of_pos (x := ((m+1 : ℕ) : ℝ) / m) (by positivity)
      have : 1 - (((m+1 : ℕ) : ℝ) / m)⁻¹ = 1 / ((m+1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- `(1 + log x)² ≤ 4 √x` para `x ≥ 1`. -/
theorem um_mais_log_sq_le (x : ℝ) (hx : 1 ≤ x) : (1 + Real.log x)^2 ≤ 4 * Real.sqrt x := by
  set t := Real.log x with ht
  have t0 : 0 ≤ t := Real.log_nonneg hx
  have hsx : Real.sqrt x = Real.exp (t/2) := by
    rw [ht, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; ring_nf
  have hexp := Real.sum_le_exp_of_nonneg (x := t/2) (by positivity) 4
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at hexp
  norm_num at hexp
  rw [hsx]
  nlinarith [sq_nonneg (t - 4), sq_nonneg t, mul_nonneg t0 (sq_nonneg (t-4))]

/-- `1/√g ≤ 2(√g − √(g−1))` para `g ≥ 1`. -/
theorem inv_sqrt_le (g : ℕ) (hg : 1 ≤ g) :
    1 / Real.sqrt g ≤ 2 * (Real.sqrt g - Real.sqrt ((g:ℝ) - 1)) := by
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have s0 : 0 < Real.sqrt g := Real.sqrt_pos.mpr (by linarith)
  have s1 : 0 ≤ Real.sqrt ((g:ℝ) - 1) := Real.sqrt_nonneg _
  have e0 : Real.sqrt g ^ 2 = g := Real.sq_sqrt (by linarith)
  have e1 : Real.sqrt ((g:ℝ) - 1) ^ 2 = g - 1 := Real.sq_sqrt (by linarith)
  have hprod : Real.sqrt g * Real.sqrt ((g:ℝ) - 1) ≤ g - 1/2 := by
    nlinarith [sq_nonneg (Real.sqrt g - Real.sqrt ((g:ℝ) - 1))]
  rw [div_le_iff₀ s0]
  nlinarith

/-- `Σ_{g=1}^{N} 1/√g ≤ 2 √N`. -/
theorem sum_inv_sqrt_le (N : ℕ) : ∑ g ∈ Icc 1 N, 1 / Real.sqrt g ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h := inv_sqrt_le (N+1) (by omega)
    push_cast at h ⊢
    have : ((N:ℝ) + 1 - 1) = N := by ring
    rw [this] at h
    linarith



theorem F_add_mul (d k L : ℕ) (h : d ∣ L) : F d (k + L) = F d k := by
  unfold F
  congr 3
  obtain ⟨c, rfl⟩ := h
  rw [Nat.add_mul_mod_self_left]

/-- Periodicidade: sobre `m` períodos de `lcm(d,e)` a soma se multiplica por `m`. -/
theorem soma_periodos (d e m : ℕ) :
    ∑ k ∈ range (m * Nat.lcm d e), F d k * F e k
      = m * ∑ k ∈ range (Nat.lcm d e), F d k * F e k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have : ∀ k, F d (m * Nat.lcm d e + k) * F e (m * Nat.lcm d e + k) = F d k * F e k := by
      intro k
      rw [add_comm, F_add_mul d k _ (Dvd.dvd.mul_left (Nat.dvd_lcm_left d e) m),
        F_add_mul e k _ (Dvd.dvd.mul_left (Nat.dvd_lcm_right d e) m)]
    simp only [this]
    push_cast; ring

/-- Média sobre um múltiplo comum `L` dos dois períodos. -/
theorem media_cov (d e L : ℕ) (hd : 0 < d) (he : 0 < e) (hL : 0 < L)
    (hdL : d ∣ L) (heL : e ∣ L) :
    (1 / (L:ℝ)) * ∑ k ∈ range L, F d k * F e k
      = ((Nat.gcd d e : ℝ)^2 - 1) / (12 * d * e) := by
  obtain ⟨m, hm⟩ : Nat.lcm d e ∣ L := Nat.lcm_dvd hdL heL
  have hl : 0 < Nat.lcm d e := Nat.lcm_pos hd he
  rw [hm, mul_comm (Nat.lcm d e) m, soma_periodos, cov_discreta d e hd he]
  have hm0 : (m:ℝ) ≠ 0 := by
    have : m ≠ 0 := by rintro rfl; simp at hm; omega
    exact_mod_cast this
  have hl0 : (Nat.lcm d e : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast
  field_simp

/-- Variância centrada de `Σ_{d ≤ N} c_d F_d` sobre um período comum `L`. -/
noncomputable def V (c : ℕ → ℝ) (N L : ℕ) : ℝ :=
  (1 / (L:ℝ)) * ∑ k ∈ range L, (∑ d ∈ Icc 1 N, c d * F d k)^2

/-- **Identidade exata da variância**: `V_N = Σ_{d,e ≤ N} c_d c_e (gcd(d,e)² − 1)/(12 d e)`. -/
theorem V_eq (c : ℕ → ℝ) (N L : ℕ) (hL : 0 < L) (hdiv : ∀ d ∈ Icc 1 N, d ∣ L) :
    V c N L = ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N,
      c d * c e * (((Nat.gcd d e : ℝ)^2 - 1) / (12 * d * e)) := by
  unfold V
  have hsq : ∀ k, (∑ d ∈ Icc 1 N, c d * F d k)^2
      = ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, c d * c e * (F d k * F e k) := by
    intro k; rw [sq, sum_mul_sum]
    apply sum_congr rfl; intro d _; apply sum_congr rfl; intro e _; ring
  simp_rw [hsq]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl; intro d hd
  rw [sum_comm, mul_sum]
  apply sum_congr rfl; intro e he
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have he0 : 0 < e := (mem_Icc.mp he).1
  rw [← media_cov d e L hd0 he0 hL (hdiv d hd) (hdiv e he), mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl; intro k _
  ring



/-- Soma de Gram `S_N = Σ_{d,e ≤ N} gcd(d,e)²/(d e)`. -/
noncomputable def S (N : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (Nat.gcd d e : ℝ)^2 / ((d:ℝ) * e)

/-- `S_N ≤ Σ_{g ≤ N} (Σ_{a ≤ N/g} 1/a)²`: `(d, e) ↦ (g, d/g, e/g)` é injetiva. -/
theorem S_le (N : ℕ) :
    S N ≤ ∑ g ∈ Icc 1 N, (∑ a ∈ Icc 1 (N / g), (1:ℝ) / a)^2 := by
  set D := Icc 1 N ×ˢ Icc 1 N with hD
  set B := (Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N)).filter
    (fun x : ℕ × ℕ × ℕ => x.2.1 ≤ N / x.1 ∧ x.2.2 ≤ N / x.1) with hB
  let ψ : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
  let h : ℕ × ℕ × ℕ → ℝ := fun x => 1 / ((x.2.1:ℝ) * x.2.2)
  have hS : S N = ∑ p ∈ D, h (ψ p) := by
    unfold S; rw [hD, sum_product]
    apply sum_congr rfl; intro d hd; apply sum_congr rfl; intro e he
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have he0 : 0 < e := (mem_Icc.mp he).1
    have hg : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left _ hd0
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left d e
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right d e
    simp only [h, ψ]
    have hda : d / Nat.gcd d e = a := Nat.div_eq_of_eq_mul_right hg ha
    have heb : e / Nat.gcd d e = b := Nat.div_eq_of_eq_mul_right hg hb
    rw [hda, heb]
    have hdR : (d:ℝ) = Nat.gcd d e * a := by exact_mod_cast ha
    have heR : (e:ℝ) = Nat.gcd d e * b := by exact_mod_cast hb
    rw [hdR, heR]
    have : (Nat.gcd d e : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    have ha0 : (a:ℝ) ≠ 0 := by
      have : a ≠ 0 := by rintro rfl; simp at ha; omega
      exact_mod_cast this
    have hb0 : (b:ℝ) ≠ 0 := by
      have : b ≠ 0 := by rintro rfl; simp at hb; omega
      exact_mod_cast this
    field_simp
  have hinj : Set.InjOn ψ (D : Set (ℕ × ℕ)) := by
    intro p _ p' _ hpp
    simp only [ψ, Prod.mk.injEq] at hpp
    obtain ⟨h1, h2, h3⟩ := hpp
    have e1 : p.1 = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have e2 : p.2 = Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have e1' : p'.1 = Nat.gcd p'.1 p'.2 * (p'.1 / Nat.gcd p'.1 p'.2) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have e2' : p'.2 = Nat.gcd p'.1 p'.2 * (p'.2 / Nat.gcd p'.1 p'.2) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    ext
    · calc p.1 = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) := e1
        _ = Nat.gcd p'.1 p'.2 * (p'.1 / Nat.gcd p'.1 p'.2) := by rw [h2, h1]
        _ = p'.1 := e1'.symm
    · calc p.2 = Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2) := e2
        _ = Nat.gcd p'.1 p'.2 * (p'.2 / Nat.gcd p'.1 p'.2) := by rw [h3, h1]
        _ = p'.2 := e2'.symm
  have hsub : D.image ψ ⊆ B := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    rw [hD, mem_product, mem_Icc, mem_Icc] at hp
    obtain ⟨⟨hd1, hdN⟩, ⟨he1, heN⟩⟩ := hp
    have hg : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left _ hd1
    have hgd : Nat.gcd p.1 p.2 ≤ p.1 := Nat.le_of_dvd hd1 (Nat.gcd_dvd_left _ _)
    have hadiv : 0 < p.1 / Nat.gcd p.1 p.2 :=
      Nat.div_pos hgd hg
    have hbdiv : 0 < p.2 / Nat.gcd p.1 p.2 :=
      Nat.div_pos (Nat.le_of_dvd he1 (Nat.gcd_dvd_right _ _)) hg
    have hal : p.1 / Nat.gcd p.1 p.2 ≤ N / Nat.gcd p.1 p.2 := Nat.div_le_div_right hdN
    have hbl : p.2 / Nat.gcd p.1 p.2 ≤ N / Nat.gcd p.1 p.2 := Nat.div_le_div_right heN
    have hNd : N / Nat.gcd p.1 p.2 ≤ N := Nat.div_le_self _ _
    simp only [hB, ψ, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨hg, by omega⟩, ⟨hadiv, by omega⟩, ⟨hbdiv, by omega⟩⟩, hal, hbl⟩
  have hnn : ∀ x ∈ B, x ∉ D.image ψ → 0 ≤ h x := by
    intro x _ _; simp only [h]; positivity
  have hB_eq : ∑ x ∈ B, h x = ∑ g ∈ Icc 1 N, (∑ a ∈ Icc 1 (N / g), (1:ℝ) / a)^2 := by
    rw [hB, sum_filter, sum_product]
    apply sum_congr rfl; intro g hg
    rw [sq, sum_mul_sum, sum_product]
    have hsplit : Icc 1 (N / g) = (Icc 1 N).filter (fun a => a ≤ N / g) := by
      ext x; simp only [mem_Icc, mem_filter]
      constructor
      · intro hx; exact ⟨⟨hx.1, le_trans hx.2 (Nat.div_le_self _ _)⟩, hx.2⟩
      · intro hx; exact ⟨hx.1.1, hx.2⟩
    rw [hsplit, sum_filter]
    apply sum_congr rfl; intro a _
    rw [sum_filter]
    dsimp only
    by_cases ha : a ≤ N / g
    · rw [if_pos ha]; apply sum_congr rfl; intro b _
      by_cases hb : b ≤ N / g
      · rw [if_pos ⟨ha, hb⟩, if_pos hb]; simp only [h]; rw [one_div_mul_one_div]
      · rw [if_neg (fun hh => hb hh.2), if_neg hb]
    · rw [if_neg ha]; apply sum_eq_zero; intro b _; rw [if_neg (fun hh => ha hh.1)]
  calc S N = ∑ p ∈ D, h (ψ p) := hS
    _ = ∑ x ∈ D.image ψ, h x := (sum_image hinj).symm
    _ ≤ ∑ x ∈ B, h x := sum_le_sum_of_subset_of_nonneg hsub hnn
    _ = _ := hB_eq


/-- `|c_d| ≤ 1` ⇒ `V_N ≤ S_N / 12`. -/
theorem V_le_S (c : ℕ → ℝ) (N L : ℕ) (hL : 0 < L) (hdiv : ∀ d ∈ Icc 1 N, d ∣ L)
    (hc : ∀ d ∈ Icc 1 N, |c d| ≤ 1) : V c N L ≤ S N / 12 := by
  rw [V_eq c N L hL hdiv, S, sum_div]
  apply sum_le_sum; intro d hd
  rw [sum_div]
  apply sum_le_sum; intro e he
  have hd0 : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
  have he0 : (0:ℝ) < e := by exact_mod_cast (mem_Icc.mp he).1
  have hg1 : (1:ℝ) ≤ Nat.gcd d e := by
    exact_mod_cast Nat.gcd_pos_of_pos_left _ (mem_Icc.mp hd).1
  have hq : 0 ≤ ((Nat.gcd d e : ℝ)^2 - 1) / (12 * d * e) := by
    apply div_nonneg _ (by positivity); nlinarith
  have hcc : c d * c e ≤ 1 := by
    have := abs_mul (c d) (c e)
    have h1 := hc d hd; have h2 := hc e he
    have : |c d * c e| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h2
    exact le_trans (le_abs_self _) this
  calc c d * c e * (((Nat.gcd d e : ℝ)^2 - 1) / (12 * d * e))
      ≤ 1 * (((Nat.gcd d e : ℝ)^2 - 1) / (12 * d * e)) := mul_le_mul_of_nonneg_right hcc hq
    _ ≤ (Nat.gcd d e : ℝ)^2 / ((d:ℝ) * e) / 12 := by
      rw [one_mul, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hd0 he0]

/-- `S_N ≤ 8 N`. -/
theorem S_le_oito (N : ℕ) : S N ≤ 8 * N := by
  refine le_trans (S_le N) ?_
  have hterm : ∀ g ∈ Icc 1 N, (∑ a ∈ Icc 1 (N / g), (1:ℝ) / a)^2
      ≤ 4 * Real.sqrt N * (1 / Real.sqrt g) := by
    intro g hg
    obtain ⟨hg1, hgN⟩ := mem_Icc.mp hg
    have hm : 1 ≤ N / g := (Nat.le_div_iff_mul_le hg1).mpr (by omega)
    have hgR : (0:ℝ) < g := by exact_mod_cast hg1
    have hx : (1:ℝ) ≤ (N:ℝ) / g := by
      rw [le_div_iff₀ hgR, one_mul]; exact_mod_cast hgN
    have h0 : 0 ≤ ∑ a ∈ Icc 1 (N / g), (1:ℝ) / a := sum_nonneg fun a _ => by positivity
    have hH : ∑ a ∈ Icc 1 (N / g), (1:ℝ) / a ≤ 1 + Real.log ((N:ℝ) / g) := by
      refine le_trans (harm_le (N / g) hm) ?_
      have hpos : (0:ℝ) < ((N / g : ℕ) : ℝ) := by exact_mod_cast hm
      have := Real.log_le_log hpos (Nat.cast_div_le (m := N) (n := g))
      linarith
    have hlog0 : 0 ≤ 1 + Real.log ((N:ℝ) / g) := by
      have := Real.log_nonneg hx; linarith
    calc (∑ a ∈ Icc 1 (N / g), (1:ℝ) / a)^2 ≤ (1 + Real.log ((N:ℝ) / g))^2 :=
          pow_le_pow_left₀ h0 hH 2
      _ ≤ 4 * Real.sqrt ((N:ℝ) / g) := um_mais_log_sq_le _ hx
      _ = 4 * Real.sqrt N * (1 / Real.sqrt g) := by
          rw [Real.sqrt_div' _ hgR.le]; ring
  calc ∑ g ∈ Icc 1 N, (∑ a ∈ Icc 1 (N / g), (1:ℝ) / a)^2
      ≤ ∑ g ∈ Icc 1 N, 4 * Real.sqrt N * (1 / Real.sqrt g) := sum_le_sum hterm
    _ = 4 * Real.sqrt N * ∑ g ∈ Icc 1 N, 1 / Real.sqrt g := by rw [mul_sum]
    _ ≤ 4 * Real.sqrt N * (2 * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le N) (by positivity)
    _ = 8 * N := by
          have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
          nlinarith [this]

/-- **Cota linear da variância**: com `|c_d| ≤ 1`, `V_N ≤ (2/3) N`. -/
theorem V_le_linear (c : ℕ → ℝ) (N L : ℕ) (hL : 0 < L) (hdiv : ∀ d ∈ Icc 1 N, d ∣ L)
    (hc : ∀ d ∈ Icc 1 N, |c d| ≤ 1) : V c N L ≤ (2/3) * N := by
  have h1 := V_le_S c N L hL hdiv hc
  have h2 := S_le_oito N
  linarith

end ATK.VarianciaPeriodica

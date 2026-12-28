import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


/-!
# Covariância periódica exata da cauda da linha #984

Para os coeficientes amortecidos de `RH.dampedMobius316` (linha 984 do registro), a cauda
`∫_0^{1/K} E_N²` se escreve com `f_d(u) = {u/d} − 1/2`. O texto do R101 da outra frente
(`periodic_bound.md`) dá a covariância exata por CRT como prova analítica em texto, sem replay no
kernel. Aqui está a versão discreta, com centro `F_d(k) = ((k mod d) − (d−1)/2)/d`:

`Σ_{k < lcm(d,e)} F_d(k) F_e(k) = lcm(d,e) · (gcd(d,e)² − 1)/(12 d e)` (`cov_discreta`).

A prova parametriza `k ↦ ((k mod d)/g, (k mod e)/g, k mod g)`, que é uma bijeção de
`range (lcm d e)` sobre `range p × range q × range g` (`g = gcd`, `d = g p`, `e = g q`): injetiva
por `Nat.mod_lcm` e com cardinais iguais. Na grade, só o termo `(r − (g−1)/2)²` sobrevive.

Isto é álgebra finita: não fecha a janela `H_N < k < K_N`, que segue aberta.
-/

open Finset

namespace ATK.CovarianciaPeriodica

/-- Centro discreto `F_d(k) = ((k mod d) − (d−1)/2)/d`. -/
noncomputable def F (d k : ℕ) : ℝ := (((k % d : ℕ) : ℝ) - ((d:ℝ) - 1) / 2) / d

theorem sum_range_cast_id (p : ℕ) : ∑ i ∈ range p, (i:ℝ) = (p:ℝ) * ((p:ℝ) - 1) / 2 := by
  induction p with
  | zero => simp
  | succ p ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_range_cast_sq (p : ℕ) :
    ∑ i ∈ range p, (i:ℝ)^2 = ((p:ℝ) - 1) * p * (2 * p - 1) / 6 := by
  induction p with
  | zero => simp
  | succ p ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_centrado (p : ℕ) : ∑ i ∈ range p, ((i:ℝ) - ((p:ℝ) - 1) / 2) = 0 := by
  rw [sum_sub_distrib, sum_range_cast_id, sum_const, card_range, nsmul_eq_mul]; ring

theorem sum_centrado_sq (g : ℕ) :
    ∑ r ∈ range g, ((r:ℝ) - ((g:ℝ) - 1) / 2)^2 = (g:ℝ) * ((g:ℝ)^2 - 1) / 12 := by
  have : ∀ r : ℝ, (r - ((g:ℝ) - 1) / 2)^2 = r^2 - ((g:ℝ) - 1) * r + ((g:ℝ) - 1)^2 / 4 := by
    intro r; ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_range_cast_sq,
    sum_range_cast_id, sum_const, card_range, nsmul_eq_mul]
  ring

/-- Soma sobre a grade `(i, j, r)`: só o termo `s_r²` sobrevive. -/
theorem soma_grade (g p q : ℕ) :
    ∑ i ∈ range p, ∑ j ∈ range q, ∑ r ∈ range g,
      ((g:ℝ) * ((i:ℝ) - ((p:ℝ)-1)/2) + ((r:ℝ) - ((g:ℝ)-1)/2)) *
      ((g:ℝ) * ((j:ℝ) - ((q:ℝ)-1)/2) + ((r:ℝ) - ((g:ℝ)-1)/2))
      = (p:ℝ) * q * ((g:ℝ) * ((g:ℝ)^2 - 1) / 12) := by
  set A : ℕ → ℝ := fun i => (g:ℝ) * ((i:ℝ) - ((p:ℝ)-1)/2)
  set Bq : ℕ → ℝ := fun j => (g:ℝ) * ((j:ℝ) - ((q:ℝ)-1)/2)
  set s : ℕ → ℝ := fun r => (r:ℝ) - ((g:ℝ)-1)/2
  have hA : ∑ i ∈ range p, A i = 0 := by simp only [A, ← mul_sum, sum_centrado, mul_zero]
  have hB : ∑ j ∈ range q, Bq j = 0 := by simp only [Bq, ← mul_sum, sum_centrado, mul_zero]
  have hs : ∑ r ∈ range g, s r ^ 2 = (g:ℝ) * ((g:ℝ)^2 - 1) / 12 := sum_centrado_sq g
  have expand : ∀ i j r, (A i + s r) * (Bq j + s r)
      = A i * Bq j + A i * s r + s r * Bq j + s r ^ 2 := by intros; ring
  show ∑ i ∈ range p, ∑ j ∈ range q, ∑ r ∈ range g, (A i + s r) * (Bq j + s r) = _
  simp only [expand, sum_add_distrib]
  simp only [← mul_sum, ← sum_mul, hA, hB, zero_mul, mul_zero, sum_const_zero, zero_add,
    sum_const, card_range, nsmul_eq_mul, hs]
  ring


/-- Identidade exata de covariância discreta (CRT), com `g = gcd(d, e)` e `L = lcm(d, e)`:
`Σ_{k<L} F_d(k) F_e(k) = L (g² − 1)/(12 d e)`. -/
theorem cov_discreta (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    ∑ k ∈ range (Nat.lcm d e), F d k * F e k
      = (Nat.lcm d e : ℝ) * ((Nat.gcd d e : ℝ)^2 - 1) / (12 * d * e) := by
  set g := Nat.gcd d e with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  obtain ⟨p, hp⟩ : g ∣ d := Nat.gcd_dvd_left d e
  obtain ⟨q, hq⟩ : g ∣ e := Nat.gcd_dvd_right d e
  have hL : Nat.lcm d e = g * p * q := by
    have h := Nat.gcd_mul_lcm d e
    rw [← hgdef] at h
    have : g * Nat.lcm d e = g * (g * p * q) := by rw [h, hp, hq]; ring
    exact Nat.eq_of_mul_eq_mul_left hg this
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hp; omega)
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
  -- a aplicação k ↦ (i, j, r)
  let φ : ℕ → ℕ × ℕ × ℕ := fun k => ((k % d) / g, (k % e) / g, k % g)
  have hmodd : ∀ k, k % d = g * ((k % d) / g) + k % g := by
    intro k
    have h1 : (k % d) % g = k % g := Nat.mod_mod_of_dvd k ⟨p, hp⟩
    have := Nat.div_add_mod (k % d) g
    omega
  have hmode : ∀ k, k % e = g * ((k % e) / g) + k % g := by
    intro k
    have h1 : (k % e) % g = k % g := Nat.mod_mod_of_dvd k ⟨q, hq⟩
    have := Nat.div_add_mod (k % e) g
    omega
  set T := range p ×ˢ range q ×ˢ range g with hT
  have hmaps : ∀ k ∈ range (Nat.lcm d e), φ k ∈ T := by
    intro k _
    simp only [hT, mem_product, mem_range, φ]
    refine ⟨?_, ?_, Nat.mod_lt _ hg⟩
    · rw [Nat.div_lt_iff_lt_mul hg]
      calc k % d < d := Nat.mod_lt k hd
        _ = p * g := by rw [hp]; ring
    · rw [Nat.div_lt_iff_lt_mul hg]
      calc k % e < e := Nat.mod_lt k he
        _ = q * g := by rw [hq]; ring
  have hinj : Set.InjOn φ (range (Nat.lcm d e) : Set ℕ) := by
    intro k hk k' hk' hkk
    simp only [coe_range, Set.mem_Iio] at hk hk'
    simp only [φ, Prod.mk.injEq] at hkk
    obtain ⟨h1, h2, h3⟩ := hkk
    have ed : k % d = k' % d := by rw [hmodd k, hmodd k', h1, h3]
    have ee : k % e = k' % e := by rw [hmode k, hmode k', h2, h3]
    have hl : Nat.ModEq (Nat.lcm d e) k k' := Nat.mod_lcm ed ee
    unfold Nat.ModEq at hl
    rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at hl
  have himage : (range (Nat.lcm d e)).image φ = T := by
    apply eq_of_subset_of_card_le
    · intro x hx; obtain ⟨k, hk, rfl⟩ := mem_image.mp hx; exact hmaps k hk
    · rw [card_image_of_injOn hinj, card_range, hT, card_product, card_product, card_range,
        card_range, card_range, hL]; apply le_of_eq; ring
  -- o somando como função de (i, j, r)
  let G : ℕ × ℕ × ℕ → ℝ := fun x =>
    ((g:ℝ) * ((x.1:ℝ) - ((p:ℝ)-1)/2) + ((x.2.2:ℝ) - ((g:ℝ)-1)/2)) *
    ((g:ℝ) * ((x.2.1:ℝ) - ((q:ℝ)-1)/2) + ((x.2.2:ℝ) - ((g:ℝ)-1)/2)) / ((d:ℝ) * e)
  have hFG : ∀ k, F d k * F e k = G (φ k) := by
    intro k
    simp only [F, G, φ]
    have e1 : ((k % d : ℕ) : ℝ) = (g:ℝ) * (((k % d) / g : ℕ) : ℝ) + ((k % g : ℕ) : ℝ) := by
      exact_mod_cast hmodd k
    have e2 : ((k % e : ℕ) : ℝ) = (g:ℝ) * (((k % e) / g : ℕ) : ℝ) + ((k % g : ℕ) : ℝ) := by
      exact_mod_cast hmode k
    have hdR : (d:ℝ) = g * p := by exact_mod_cast hp
    have heR : (e:ℝ) = g * q := by exact_mod_cast hq
    rw [e1, e2]
    have hd0 : (d:ℝ) ≠ 0 := by positivity
    have he0 : (e:ℝ) ≠ 0 := by positivity
    rw [div_mul_div_comm]
    congr 1
    rw [hdR, heR]; ring
  calc ∑ k ∈ range (Nat.lcm d e), F d k * F e k
      = ∑ k ∈ range (Nat.lcm d e), G (φ k) := sum_congr rfl fun k _ => hFG k
    _ = ∑ x ∈ T, G x := by rw [← himage, sum_image hinj]
    _ = (∑ i ∈ range p, ∑ j ∈ range q, ∑ r ∈ range g,
          ((g:ℝ) * ((i:ℝ) - ((p:ℝ)-1)/2) + ((r:ℝ) - ((g:ℝ)-1)/2)) *
          ((g:ℝ) * ((j:ℝ) - ((q:ℝ)-1)/2) + ((r:ℝ) - ((g:ℝ)-1)/2))) / ((d:ℝ) * e) := by
          rw [hT, sum_product, Finset.sum_div]; apply sum_congr rfl; intro i _
          rw [sum_product, Finset.sum_div]; apply sum_congr rfl; intro j _
          rw [Finset.sum_div]
    _ = _ := by
          rw [soma_grade]
          have hdR : (d:ℝ) = g * p := by exact_mod_cast hp
          have heR : (e:ℝ) = g * q := by exact_mod_cast hq
          have hLR : (Nat.lcm d e : ℝ) = g * p * q := by exact_mod_cast hL
          rw [hLR, hdR, heR]
          have : (g:ℝ) ≠ 0 := by positivity
          have : (p:ℝ) ≠ 0 := by positivity
          have : (q:ℝ) ≠ 0 := by positivity
          rw [div_eq_div_iff (by positivity) (by positivity)]
          ring

end ATK.CovarianciaPeriodica


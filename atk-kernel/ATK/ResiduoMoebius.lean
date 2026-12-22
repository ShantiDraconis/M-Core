import ATK.SetaDN

/-!
# Resíduo de Möbius corrigido `B_N(m)`

Coeficientes `c_k = μ(k) − N·A_N·𝟙_{k=N}`, `A_N = Σ_{k≤N} μ(k)/k`; o resíduo
`R_N = χ + Σ μ(k) ρ_k − N A_N ρ_N` é suportado em `(0, 1]` e, com `y = 1/t`, constante em cada
`[m, m+1)`: vale `B_N(m)`.

* `B`: `B_N(m) = 1 − Σ_{k≤N} μ(k)⌊m/k⌋ + N·A_N·⌊m/N⌋`.
* `B_eq_soma_alta`: para `m ≥ N ≥ 1`, `B_N(m) = Σ_{N<k≤m} μ(k)⌊m/k⌋ + N·A_N·⌊m/N⌋`
  (identidade de Möbius `ATK.SetaDN.moebius_floor`).
* `B_nulo_abaixo`: `1 ≤ m < N ⇒ B_N(m) = 0` (a série começa em `m = N`).
* `B_frac`: `B_N(m) = 1 + Σ_{k≤N} μ(k){m/k} − N·A_N{m/N}` (os termos lineares em `m` cancelam).
* `B_periodico`: se todo `k ≤ N` divide `L`, `B_N(m + L) = B_N(m)`; em particular para
  `L_N = mmc(1, …, N)` (`B_periodico_mmc`).
* `media_periodica`: `(1/L) Σ_{r<L} B_N(r) = 1 + (M(N) − N·A_N)/2`, `M` = função de Mertens.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ATK.ResiduoMoebius

/-- `A_N = Σ_{k≤N} μ(k)/k`. -/
noncomputable def A (N : ℕ) : ℝ := ∑ k ∈ Ioc 0 N, (μ k : ℝ) / k

/-- Função de Mertens. -/
def M (N : ℕ) : ℤ := ∑ k ∈ Ioc 0 N, μ k

/-- O resíduo `B_N(m)`. -/
noncomputable def B (N m : ℕ) : ℝ :=
  1 - ∑ k ∈ Ioc 0 N, (μ k : ℝ) * ((m / k : ℕ) : ℝ) + N * A N * ((m / N : ℕ) : ℝ)

theorem moebius_floor_real (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Ioc 0 m, (μ k : ℝ) * ((m / k : ℕ) : ℝ) = 1 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (ATK.SetaDN.moebius_floor m hm)
  push_cast at h
  exact h

theorem B_eq_soma_alta {N m : ℕ} (hN : 1 ≤ N) (hm : N ≤ m) :
    B N m = ∑ k ∈ Ioc N m, (μ k : ℝ) * ((m / k : ℕ) : ℝ) + N * A N * ((m / N : ℕ) : ℝ) := by
  have h := moebius_floor_real m (hN.trans hm)
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le N) hm] at h
  simp only [B]; linarith

theorem B_nulo_abaixo {N m : ℕ} (hm1 : 1 ≤ m) (hm : m < N) : B N m = 0 := by
  have h := moebius_floor_real m hm1
  have hsplit := Finset.sum_Ioc_consecutive (fun k => (μ k : ℝ) * ((m / k : ℕ) : ℝ))
    (Nat.zero_le m) hm.le
  have hz : ∑ k ∈ Ioc m N, (μ k : ℝ) * ((m / k : ℕ) : ℝ) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [mem_Ioc] at hk
    rw [Nat.div_eq_of_lt (by omega)]; simp
  simp only [B, Nat.div_eq_of_lt hm, Nat.cast_zero, mul_zero, add_zero]
  linarith

/-- `⌊m/k⌋ = m/k − (m mod k)/k` em `ℝ`. -/
theorem div_cast (m k : ℕ) (hk : 0 < k) :
    ((m / k : ℕ) : ℝ) = (m : ℝ) / k - ((m % k : ℕ) : ℝ) / k := by
  have h := Nat.div_add_mod m k
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  have : (k : ℝ) * ((m / k : ℕ) : ℝ) + ((m % k : ℕ) : ℝ) = m := by exact_mod_cast h
  linarith

/-- **Forma fracionária.** -/
theorem B_frac {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    B N m = 1 + ∑ k ∈ Ioc 0 N, (μ k : ℝ) * (((m % k : ℕ) : ℝ) / k) -
      N * A N * (((m % N : ℕ) : ℝ) / N) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hs : ∑ k ∈ Ioc 0 N, (μ k : ℝ) * ((m / k : ℕ) : ℝ) =
      (m : ℝ) * A N - ∑ k ∈ Ioc 0 N, (μ k : ℝ) * (((m % k : ℕ) : ℝ) / k) := by
    rw [A, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ioc] at hk
    rw [div_cast m k hk.1]; ring
  simp only [B, hs, div_cast m N (by omega)]
  field_simp
  ring

/-- **Periodicidade.** -/
theorem B_periodico {N L : ℕ} (hN : 1 ≤ N) (hL : ∀ k ∈ Ioc 0 N, k ∣ L) (m : ℕ) :
    B N (m + L) = B N m := by
  rw [B_frac hN, B_frac hN]
  have hmod : ∀ k ∈ Ioc 0 N, (m + L) % k = m % k := fun k hk => by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hL k hk), add_zero, Nat.mod_mod]
  have hNmem : N ∈ Ioc 0 N := by simp; omega
  rw [hmod N hNmem]
  congr 2
  exact sum_congr rfl fun k hk => by rw [hmod k hk]

/-- `L_N = mmc(1, …, N)`. -/
def L (N : ℕ) : ℕ := (Ioc 0 N).lcm id

theorem L_pos (N : ℕ) : 0 < L N := by
  rw [L, Nat.pos_iff_ne_zero, Ne, Finset.lcm_eq_zero_iff]
  simp

theorem B_periodico_mmc {N : ℕ} (hN : 1 ≤ N) (m : ℕ) : B N (m + L N) = B N m :=
  B_periodico hN (fun k hk => Finset.dvd_lcm hk) m

/-- `Σ_{r < L} (r mod k) = (L/k)·k(k−1)/2` quando `k ∣ L`. -/
theorem soma_mod (k q : ℕ) :
    (∑ r ∈ range (k * q), ((r % k : ℕ) : ℝ)) = q * ((k : ℝ) * (k - 1) / 2) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have hk : ∑ x ∈ range k, (((k * q + x) % k : ℕ) : ℝ) = (k : ℝ) * (k - 1) / 2 := by
      have : ∀ x ∈ range k, (((k * q + x) % k : ℕ) : ℝ) = (x : ℝ) := fun x hx => by
        rw [mem_range] at hx
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
      rw [sum_congr rfl this]
      have h2 := Finset.sum_range_id_mul_two k
      have : (∑ x ∈ range k, (x : ℝ)) * 2 = k * (k - 1) := by
        have h2' : ((∑ i ∈ range k, i : ℕ) : ℝ) * 2 = ((k * (k - 1) : ℕ) : ℝ) := by
          exact_mod_cast h2
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · push_cast [Nat.cast_sub hk] at h2'; linarith
      linarith
    rw [hk]; push_cast; ring

/-- **Média periódica**: `(1/L) Σ_{r<L} B_N(r) = 1 + (M(N) − N·A_N)/2`. -/
theorem media_periodica {N L : ℕ} (hN : 1 ≤ N) (hL0 : 0 < L) (hL : ∀ k ∈ Ioc 0 N, k ∣ L) :
    (∑ r ∈ range L, B N r) / L = 1 + ((M N : ℝ) - N * A N) / 2 := by
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL0.ne'
  have hmed : ∀ k ∈ Ioc 0 N,
      (∑ r ∈ range L, ((r % k : ℕ) : ℝ) / k) = L * (((k : ℝ) - 1) / (2 * k)) := by
    intro k hk
    have hk0 : 0 < k := (mem_Ioc.mp hk).1
    obtain ⟨q, hq⟩ := hL k hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    rw [← sum_div, hq, soma_mod]
    push_cast; field_simp
  have hNmem : N ∈ Ioc 0 N := by simp; omega
  have hsum : ∑ r ∈ range L, B N r = L + ∑ k ∈ Ioc 0 N, (μ k : ℝ) * (L * (((k : ℝ) - 1) / (2 * k)))
      - N * A N * (L * (((N : ℝ) - 1) / (2 * N))) := by
    simp_rw [B_frac hN]
    rw [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
      sum_comm, ← mul_sum, hmed N hNmem]
    congr 2
    refine sum_congr rfl fun k hk => ?_
    rw [← mul_sum, hmed k hk]
  have hterm : ∑ k ∈ Ioc 0 N, (μ k : ℝ) * (((k : ℝ) - 1) / (2 * k)) = ((M N : ℝ) - A N) / 2 := by
    rw [M, A]; push_cast
    rw [sub_div, sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hk).1.ne'
    field_simp
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [hsum]
  have h2 : ∑ k ∈ Ioc 0 N, (μ k : ℝ) * (L * (((k : ℝ) - 1) / (2 * k))) =
      L * (((M N : ℝ) - A N) / 2) := by
    rw [← hterm, mul_sum]; refine sum_congr rfl fun k _ => by ring
  rw [h2]
  field_simp
  ring

/-! ## Cauda por Abel e blocos diádicos -/

/-- Soma por partes. -/
theorem abel_identidade (b w : ℕ → ℝ) (H : ℕ) :
    ∑ i ∈ range H, b i * w i = (∑ i ∈ range H, b i) * w H +
      ∑ i ∈ range H, (∑ j ∈ range (i + 1), b j) * (w i - w (i + 1)) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (∑ j ∈ range (i + 1), b j) * (w i - w (i + 1))),
      sum_range_succ b]
    ring

/-- **Desigualdade de Abel**: somas parciais limitadas por `C` e pesos decrescentes não negativos
dão `|Σ b_i w_i| ≤ C·w_0`. -/
theorem abel_cota (b w : ℕ → ℝ) (C : ℝ) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (hS : ∀ H, |∑ i ∈ range H, b i| ≤ C) (H : ℕ) :
    |∑ i ∈ range H, b i * w i| ≤ C * w 0 := by
  rw [abel_identidade]
  have htel : ∑ i ∈ range H, (w i - w (i + 1)) = w 0 - w H := by
    induction H with
    | zero => simp
    | succ H ih => rw [sum_range_succ, ih]; ring
  have h1 : |(∑ i ∈ range H, b i) * w H| ≤ C * w H := by
    rw [abs_mul, abs_of_nonneg (hw0 H)]; exact mul_le_mul_of_nonneg_right (hS H) (hw0 H)
  have h2 : |∑ i ∈ range H, (∑ j ∈ range (i + 1), b j) * (w i - w (i + 1))| ≤
      C * (w 0 - w H) := by
    rw [← htel, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have hd : 0 ≤ w i - w (i + 1) := sub_nonneg.mpr (hw (Nat.le_succ i))
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right (hS (i + 1)) hd
  calc _ ≤ |(∑ i ∈ range H, b i) * w H| +
        |∑ i ∈ range H, (∑ j ∈ range (i + 1), b j) * (w i - w (i + 1))| := abs_add_le _ _
    _ ≤ C * w H + C * (w 0 - w H) := add_le_add h1 h2
    _ = C * w 0 := by ring

/-- Pesos `1/(m(m+1))` a partir de `X`. -/
noncomputable def peso (X i : ℕ) : ℝ := 1 / (((X + i : ℕ) : ℝ) * ((X + i : ℕ) + 1))

theorem peso_antitone (X : ℕ) (hX : 1 ≤ X) : Antitone (peso X) := by
  intro i j hij
  unfold peso
  have h1 : (0 : ℝ) < ((X + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < X + i)
  have h2 : ((X + i : ℕ) : ℝ) ≤ ((X + j : ℕ) : ℝ) := by exact_mod_cast (by omega : X + i ≤ X + j)
  gcongr

theorem peso_nonneg (X i : ℕ) : 0 ≤ peso X i := by unfold peso; positivity

/-- **Cauda finita por Abel**: se as somas de `B² − 𝒬` em janelas a partir de `X` são limitadas
por `C`, então `|Σ_{X ≤ m < X+H} (B(m)² − 𝒬)/(m(m+1))| ≤ C/(X(X+1))` para todo `H`. -/
theorem cauda_abel (b : ℕ → ℝ) (X : ℕ) (hX : 1 ≤ X) (C : ℝ)
    (hS : ∀ H, |∑ i ∈ range H, b (X + i)| ≤ C) (H : ℕ) :
    |∑ i ∈ range H, b (X + i) * peso X i| ≤ C / ((X : ℝ) * (X + 1)) := by
  have := abel_cota (fun i => b (X + i)) (peso X) C (peso_antitone X hX) (peso_nonneg X) hS H
  simpa [peso, div_eq_mul_inv] using this

/-- **Bloco diádico**: para `m ∈ [2ʲN, 2ʲ⁺¹N)`,
`(1/(4N))·2^{−j}·(1/(2ʲN)) ≤ 1/(m(m+1)) ≤ (1/N)·2^{−j}·(1/(2ʲN))`. -/
theorem peso_bloco {N j m : ℕ} (hN : 1 ≤ N) (h1 : 2 ^ j * N ≤ m) (h2 : m < 2 ^ (j + 1) * N) :
    1 / (4 * N) * (1 / 2 ^ j) * (1 / (2 ^ j * N)) ≤ 1 / ((m : ℝ) * (m + 1)) ∧
      1 / ((m : ℝ) * (m + 1)) ≤ 1 / N * (1 / 2 ^ j) * (1 / (2 ^ j * N)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have hm1 : ((2 : ℝ) ^ j * N) ≤ m := by exact_mod_cast h1
  have hm2 : (m : ℝ) + 1 ≤ 2 ^ (j + 1) * N := by
    have : m + 1 ≤ 2 ^ (j + 1) * N := h2
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
  constructor
  · rw [show (1 : ℝ) / (4 * N) * (1 / 2 ^ j) * (1 / (2 ^ j * N)) = 1 / ((2 ^ (j + 1) * N) ^ 2) by
      rw [pow_succ]; field_simp; ring]
    apply one_div_le_one_div_of_le (by positivity)
    calc (m : ℝ) * (m + 1) ≤ (2 ^ (j + 1) * N) * (2 ^ (j + 1) * N) := by
          apply mul_le_mul (by linarith) hm2 (by positivity) (by positivity)
      _ = _ := by ring
  · rw [show (1 : ℝ) / N * (1 / 2 ^ j) * (1 / (2 ^ j * N)) = 1 / ((2 ^ j * N) ^ 2) by
      field_simp]
    apply one_div_le_one_div_of_le (by positivity)
    have := mul_le_mul hm1 (by linarith : (2 : ℝ) ^ j * N ≤ m + 1) (by positivity) (by positivity)
    nlinarith

end ATK.ResiduoMoebius

#print axioms ATK.ResiduoMoebius.B_eq_soma_alta
#print axioms ATK.ResiduoMoebius.B_nulo_abaixo
#print axioms ATK.ResiduoMoebius.B_frac
#print axioms ATK.ResiduoMoebius.B_periodico_mmc
#print axioms ATK.ResiduoMoebius.media_periodica
#print axioms ATK.ResiduoMoebius.abel_cota
#print axioms ATK.ResiduoMoebius.cauda_abel
#print axioms ATK.ResiduoMoebius.peso_bloco

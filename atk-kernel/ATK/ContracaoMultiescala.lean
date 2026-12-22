import ATK.ContracaoDN

/-!
# ATK — Contração de `D_N` na escala certa: `N ↦ N²`

`ATK.ContracaoDN` certifica que a contração por duplicação `D_{2N} ≤ q·D_N` (`q < 1`) basta para RH,
mas é **incompatível** com o piso `D_N ≥ c/log(N+2)` de Báez-Duarte–Balazard–Landreau–Saias (2000) e
Burnol (2002) (`sem_contracao_de_piso_log`). Com `D_N ~ C₀/log N`, `D_{2N}/D_N → 1`.

A escala compatível com o piso é a do quadrado. Aqui:

* `iter_quadrado`: `D_{N²} ≤ q·D_N` para `N ≥ N₀` dá `D_{M^(2^k)} ≤ q^k·D_M`;
* `tendsto_zero_de_quadrado`, **`riemann_de_contracao_quadrado`**: com `q < 1`, `D_N → 0` e, pela ponte
  B1 já provada, **RH**;
* **`quadrado_exige_meio`**: com um piso `D_N ≥ c/log(N+2)`, qualquer contração por quadrado válida a
  partir de algum `N₀` tem `q ≥ 1/2`; `contracao_quadrado_DN` é a forma para `D_N` sob `PisoLog`.

Janela que sobra: `1/2 ≤ q < 1`. Com `D_N ~ C₀/log N`, `D_{N²}/D_N → 1/2`. Na tabela
`pesquisa/rodada2/dados/RH_Gram_DN.tsv`, `D_{N²}/D_N ∈ [0,429; 0,510]` para `N ∈ [10, 89]` (amostra
finita: não decide nada, `ATK.ContracaoDN.amostra_finita_nao_decide`).

Nada aqui assume RH. A hipótese `∀ N ≥ N₀, D_{N²} ≤ q·D_N` é aberta.
-/

open Filter Topology

namespace ATK.ContracaoMultiescala

open ATK.Conditional.Riemann ATK.RiemannConcrete ATK.BaezDuarteBridge ATK.ContracaoDN

/-- **Iteração na escala do quadrado.** -/
theorem iter_quadrado {D : ℕ → ℝ} {q : ℝ} {N₀ : ℕ} (hc : ∀ N ≥ N₀, D (N ^ 2) ≤ q * D N)
    (hq0 : 0 ≤ q) {M : ℕ} (hM : N₀ ≤ M) (k : ℕ) : D (M ^ (2 ^ k)) ≤ q ^ k * D M := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : N₀ ≤ M ^ (2 ^ k) := le_trans hM (Nat.le_self_pow (by positivity) M)
    calc D (M ^ (2 ^ (k + 1))) = D ((M ^ (2 ^ k)) ^ 2) := by rw [pow_succ, pow_mul]
      _ ≤ q * D (M ^ (2 ^ k)) := hc _ hk
      _ ≤ q * (q ^ k * D M) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (k + 1) * D M := by ring

/-- **Contração por quadrado ⇒ limite zero.** -/
theorem tendsto_zero_de_quadrado {D : ℕ → ℝ} (hD : Antitone D) (h0 : ∀ n, 0 ≤ D n)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N₀ : ℕ}
    (hc : ∀ N ≥ N₀, D (N ^ 2) ≤ q * D N) : Tendsto D atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range D) := ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n⟩
  have hL := tendsto_atTop_ciInf hD hbdd
  have hinf0 : 0 ≤ ⨅ n, D n := le_ciInf h0
  have hle : ∀ k : ℕ, ⨅ n, D n ≤ q ^ k * D N₀ := fun k =>
    (ciInf_le hbdd _).trans (iter_quadrado hc hq0 le_rfl k)
  have hlim : Tendsto (fun k : ℕ => q ^ k * D N₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (D N₀)
  have hinf : ⨅ n, D n = 0 := le_antisymm (ge_of_tendsto' hlim hle) hinf0
  rwa [hinf] at hL

/-- **Contração de `D_N` por quadrado ⇒ RH** (via a ponte B1 provada). -/
theorem riemann_de_contracao_quadrado {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N₀ : ℕ}
    (hc : ∀ N ≥ N₀, DN (N ^ 2) ≤ q * DN N) : RiemannHypothesis := by
  have h := tendsto_zero_de_quadrado DN_antitone DN_nonneg hq0 hq1 hc
  exact riemann_of_iInf_zero (tendsto_nhds_unique DN_tendsto_iInf h)

/-- `xⁿ + 2 ≤ (x + 2)ⁿ` para `x ≥ 0`, `n ≥ 1`. -/
theorem pow_add_dois_le (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 1 ≤ n) : x ^ n + 2 ≤ (x + 2) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hxn : 0 ≤ x ^ n := pow_nonneg hx n
    calc x ^ (n + 1) + 2 ≤ (x ^ n + 2) * (x + 2) := by rw [pow_succ]; nlinarith
      _ ≤ (x + 2) ^ n * (x + 2) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (x + 2) ^ (n + 1) := by ring

/-- `log(M^(2^k) + 2) ≤ 2^k·log(M + 2)`. -/
theorem log_pow_quadrado_le (M k : ℕ) :
    Real.log (((M ^ (2 ^ k) : ℕ) : ℝ) + 2) ≤ 2 ^ k * Real.log ((M : ℝ) + 2) := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hle : ((M ^ (2 ^ k) : ℕ) : ℝ) + 2 ≤ ((M : ℝ) + 2) ^ (2 ^ k) := by
    push_cast
    exact pow_add_dois_le (M : ℝ) hM (2 ^ k) hk
  have hpos : (0 : ℝ) < ((M ^ (2 ^ k) : ℕ) : ℝ) + 2 := by positivity
  calc Real.log (((M ^ (2 ^ k) : ℕ) : ℝ) + 2) ≤ Real.log (((M : ℝ) + 2) ^ (2 ^ k)) :=
        Real.log_le_log hpos hle
    _ = 2 ^ k * Real.log ((M : ℝ) + 2) := by
        first
          | simp [Real.log_pow]
          | (rw [Real.log_pow]; push_cast; ring)

/-- **Com um piso logarítmico, a contração por quadrado exige `q ≥ 1/2`.** -/
theorem quadrado_exige_meio {D : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {N₁ : ℕ}
    (hpiso : ∀ N ≥ N₁, c / Real.log ((N : ℝ) + 2) ≤ D N) {q : ℝ} (hq0 : 0 ≤ q) {N₀ : ℕ}
    (hcon : ∀ N ≥ N₀, D (N ^ 2) ≤ q * D N) : 1 / 2 ≤ q := by
  by_contra hq
  push_neg at hq
  set M := max (max N₀ N₁) 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMN₀ : N₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMN₁ : N₁ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  set L := Real.log ((M : ℝ) + 2) with hLdef
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hL : 0 < L := Real.log_pos (by linarith)
  have key : ∀ k : ℕ, c ≤ (2 * q) ^ k * (L * D M) := by
    intro k
    have hN : N₁ ≤ M ^ (2 ^ k) := le_trans hMN₁ (Nat.le_self_pow (by positivity) M)
    have h1 := hpiso _ hN
    have h2 := iter_quadrado hcon hq0 hMN₀ k
    have h3 := log_pow_quadrado_le M k
    have hlogpos : 0 < Real.log (((M ^ (2 ^ k) : ℕ) : ℝ) + 2) :=
      Real.log_pos (by have : (0 : ℝ) ≤ ((M ^ (2 ^ k) : ℕ) : ℝ) := by positivity
                       linarith)
    have h4 : c ≤ D (M ^ (2 ^ k)) * Real.log (((M ^ (2 ^ k) : ℕ) : ℝ) + 2) := by
      rwa [div_le_iff₀ hlogpos] at h1
    have hD0 : 0 ≤ D (M ^ (2 ^ k)) := le_trans (div_nonneg hc.le hlogpos.le) h1
    calc c ≤ D (M ^ (2 ^ k)) * Real.log (((M ^ (2 ^ k) : ℕ) : ℝ) + 2) := h4
      _ ≤ D (M ^ (2 ^ k)) * (2 ^ k * L) := mul_le_mul_of_nonneg_left h3 hD0
      _ ≤ (q ^ k * D M) * (2 ^ k * L) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 * q) ^ k * (L * D M) := by rw [mul_pow]; ring
  have h2q0 : 0 ≤ 2 * q := by linarith
  have h2q1 : 2 * q < 1 := by linarith
  have hlim : Tendsto (fun k : ℕ => (2 * q) ^ k * (L * D M)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h2q0 h2q1).mul_const (L * D M)
  have := ge_of_tendsto' hlim key
  linarith

/-- **Para `D_N`, sob o piso de BBLS/Burnol**: toda contração por quadrado tem `q ≥ 1/2`. -/
theorem contracao_quadrado_DN (h : PisoLog) {q : ℝ} (hq0 : 0 ≤ q) {N₀ : ℕ}
    (hc : ∀ N ≥ N₀, DN (N ^ 2) ≤ q * DN N) : 1 / 2 ≤ q := by
  obtain ⟨c, hc0, N₁, hp⟩ := h
  exact quadrado_exige_meio hc0 hp hq0 hc

end ATK.ContracaoMultiescala

#print axioms ATK.ContracaoMultiescala.iter_quadrado
#print axioms ATK.ContracaoMultiescala.tendsto_zero_de_quadrado
#print axioms ATK.ContracaoMultiescala.riemann_de_contracao_quadrado
#print axioms ATK.ContracaoMultiescala.pow_add_dois_le
#print axioms ATK.ContracaoMultiescala.log_pow_quadrado_le
#print axioms ATK.ContracaoMultiescala.quadrado_exige_meio
#print axioms ATK.ContracaoMultiescala.contracao_quadrado_DN

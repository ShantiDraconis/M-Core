import ATK.Oraculo.Coexistencia20261229
import ATK.ZetaRegiao
import ATK.BealCompleto

/-!
# Oráculo, rodada 3: peças menores dos resíduos (29/12/2026)

Termos escritos no kernel para peças **estritamente menores** que as folhas, com a cadeia
peça → resíduo → folha explícita.

* **RH, altura limitada.** `ZAte σ₀ T`: nenhum zero de ζ com `Re s ≥ σ₀` e `|Im s| ≤ T`.
  Provado: `ZAte (1 − 1/(256·A T)) T` para todo `T ≥ 0`, a partir de `ZetaRegiao.faixa_estreitada`.
  Resíduo com altura: `ResiduoRHAltura T` (faixa `1/2 < σ₀ < 1 − 1/(256·A T)`), e
  `rh_iff_residuo_altura : RiemannHypothesis ↔ ∀ T ≥ 0, ResiduoRHAltura T`.
* **Beal, bases limitadas.** `PecaBealAte N x y z`: sem solução coprima com `a, b ≤ N` (o `c` é livre).
  Provado por reflexão no kernel para `N = 20` e os 25 triplos residuais com `3 ≤ x ≤ y ≤ 6`
  (mais os simétricos `y, x, z`). `PecaBeal x y z ↔ ∀ N, PecaBealAte N x y z`.

Nenhuma folha fecha: o resíduo de cada uma continua equivalente a ela.
-/

open Complex

namespace ATK.Oraculo.Pecas

/-! ## RH: semiplanos em altura limitada -/

/-- Peça de RH com altura: nenhum zero com `Re s ≥ σ₀` e `|Im s| ≤ T`. -/
def ZAte (σ₀ T : ℝ) : Prop := ∀ s : ℂ, σ₀ ≤ s.re → |s.im| ≤ T → riemannZeta s ≠ 0

theorem A_mono {t u : ℝ} (h : |t| ≤ |u|) : ATK.ZetaRegiao.A t ≤ ATK.ZetaRegiao.A u := by
  unfold ATK.ZetaRegiao.A
  have ht := abs_nonneg t
  gcongr

/-- **Termo novo**: a região sem zeros em altura `≤ T` chega a `σ₀ = 1 − 1/(256·A T)`. -/
theorem zAte_regiao {T : ℝ} (hT : 0 ≤ T) : ZAte (1 - 1 / (256 * ATK.ZetaRegiao.A T)) T := by
  intro s hs hT' hz
  have hA := ATK.ZetaRegiao.A_ge T
  have hc : 1 / (256 * ATK.ZetaRegiao.A T) ≤ 1 / 256 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  have hmem : s ∈ ATK.ZetaSimetria.Z := ⟨hz, by linarith, by linarith⟩
  have hf := (ATK.ZetaRegiao.faixa_estreitada s hmem).2
  have hAs := ATK.ZetaRegiao.A_ge s.im
  have hmono : ATK.ZetaRegiao.A s.im ≤ ATK.ZetaRegiao.A T := A_mono (by rwa [abs_of_nonneg hT])
  have : 1 / (256 * ATK.ZetaRegiao.A T) ≤ 1 / (256 * ATK.ZetaRegiao.A s.im) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  linarith

theorem zAte_mono {a b T : ℝ} (hab : a ≤ b) (h : ZAte a T) : ZAte b T :=
  fun s hs hT => h s (hab.trans hs) hT

/-- Resíduo de RH em altura `T`: só a faixa que a região provada não cobre. -/
def ResiduoRHAltura (T : ℝ) : Prop :=
  ∀ σ₀ : ℝ, 1 / 2 < σ₀ → σ₀ < 1 - 1 / (256 * ATK.ZetaRegiao.A T) → ZAte σ₀ T

/-- Cadeia peça → folha: **RH ↔ resíduo em toda altura**. -/
theorem rh_iff_residuo_altura :
    RiemannHypothesis ↔ ∀ T : ℝ, 0 ≤ T → ResiduoRHAltura T := by
  constructor
  · intro h T _ σ₀ hσ _ s hs _
    exact ATK.SubelosRH.Z_de_rh h hσ s hs
  · intro h
    refine ATK.SubelosRH.rh_iff_Z.mpr fun σ₀ hσ s hs => ?_
    have hT : 0 ≤ |s.im| := abs_nonneg _
    by_cases hlt : σ₀ < 1 - 1 / (256 * ATK.ZetaRegiao.A |s.im|)
    · exact h |s.im| hT σ₀ hσ hlt s hs le_rfl
    · exact zAte_regiao hT s (le_trans (not_lt.mp hlt) hs) le_rfl

/-! ## Beal: bases limitadas -/

/-- Peça de Beal com bases `a, b ≤ N` (o `c` é livre). -/
def PecaBealAte (N x y z : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ≤ N → b ≤ N → a.Coprime b → a ^ x + b ^ y ≠ c ^ z

theorem pecaBeal_iff (x y z : ℕ) :
    ATK.Oraculo.Coexistencia.PecaBeal x y z ↔ ∀ N, PecaBealAte N x y z := by
  constructor
  · intro h N a b c ha hb hc _ _ hab; exact h a b c ha hb hc hab
  · intro h a b c ha hb hc hab
    exact h (max a b) a b c ha hb hc (le_max_left _ _) (le_max_right _ _) hab

theorem pecaBealAte_simetrica {N x y z : ℕ} (h : PecaBealAte N x y z) : PecaBealAte N y x z := by
  intro a b c ha hb hc haN hbN hab he
  exact h b a c hb ha hc hbN haN hab.symm (by rw [← he, add_comm])

/-- Verificador: `c` só pode ir até `M` porque `N^x + N^y < (M+1)^z`. -/
def chkT (N M x y z : ℕ) : Bool :=
  (List.range (N+1)).all fun a => (List.range (N+1)).all fun b =>
    !(0 < a && 0 < b && Nat.gcd a b == 1) ||
    (let s := a ^ x + b ^ y
     (List.range (M+1)).all fun c => c ^ z != s)

theorem chkT_correto {N M x y z : ℕ} (hM : N ^ x + N ^ y < (M + 1) ^ z)
    (h : chkT N M x y z = true) : PecaBealAte N x y z := by
  intro a b c ha hb hc haN hbN hab he
  have hz : z ≠ 0 := by
    rintro rfl
    have := Nat.one_le_pow x a ha; have := Nat.one_le_pow y b hb
    rw [pow_zero] at he; omega
  have hcM : c < M + 1 := by
    rw [← Nat.pow_lt_pow_iff_left hz, ← he]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.pow_le_pow_left haN x) (Nat.pow_le_pow_left hbN y)) hM
  simp only [chkT, List.all_eq_true, List.mem_range] at h
  have h1 := h a (by omega) b (by omega)
  have hg : (0 < a && 0 < b && Nat.gcd a b == 1) = true := by
    simp [ha, hb, Nat.Coprime.gcd_eq_one hab]
  rw [hg] at h1
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h1
  exact h1 c hcM he.symm

theorem residual_3_3_4 : ATK.BealCompleto.ResidualFinal 3 3 4 := by decide
theorem residual_3_3_5 : ATK.BealCompleto.ResidualFinal 3 3 5 := by decide
theorem residual_3_4_3 : ATK.BealCompleto.ResidualFinal 3 4 3 := by decide
theorem residual_3_4_4 : ATK.BealCompleto.ResidualFinal 3 4 4 := by decide
theorem residual_3_4_5 : ATK.BealCompleto.ResidualFinal 3 4 5 := by decide
theorem residual_3_4_6 : ATK.BealCompleto.ResidualFinal 3 4 6 := by decide
theorem residual_3_5_3 : ATK.BealCompleto.ResidualFinal 3 5 3 := by decide
theorem residual_3_5_4 : ATK.BealCompleto.ResidualFinal 3 5 4 := by decide
theorem residual_3_5_5 : ATK.BealCompleto.ResidualFinal 3 5 5 := by decide
theorem residual_3_5_6 : ATK.BealCompleto.ResidualFinal 3 5 6 := by decide
theorem residual_3_6_4 : ATK.BealCompleto.ResidualFinal 3 6 4 := by decide
theorem residual_3_6_5 : ATK.BealCompleto.ResidualFinal 3 6 5 := by decide
theorem residual_4_4_5 : ATK.BealCompleto.ResidualFinal 4 4 5 := by decide
theorem residual_4_5_3 : ATK.BealCompleto.ResidualFinal 4 5 3 := by decide
theorem residual_4_5_4 : ATK.BealCompleto.ResidualFinal 4 5 4 := by decide
theorem residual_4_5_5 : ATK.BealCompleto.ResidualFinal 4 5 5 := by decide
theorem residual_4_5_6 : ATK.BealCompleto.ResidualFinal 4 5 6 := by decide
theorem residual_4_6_3 : ATK.BealCompleto.ResidualFinal 4 6 3 := by decide
theorem residual_4_6_5 : ATK.BealCompleto.ResidualFinal 4 6 5 := by decide
theorem residual_4_6_6 : ATK.BealCompleto.ResidualFinal 4 6 6 := by decide
theorem residual_5_6_3 : ATK.BealCompleto.ResidualFinal 5 6 3 := by decide
theorem residual_5_6_4 : ATK.BealCompleto.ResidualFinal 5 6 4 := by decide
theorem residual_5_6_5 : ATK.BealCompleto.ResidualFinal 5 6 5 := by decide
theorem residual_5_6_6 : ATK.BealCompleto.ResidualFinal 5 6 6 := by decide
theorem residual_6_6_5 : ATK.BealCompleto.ResidualFinal 6 6 5 := by decide

theorem beal_ate20_3_3_4 : PecaBealAte 20 3 3 4 :=
  chkT_correto (M := 11) (by norm_num) (by decide +kernel)

theorem beal_ate20_3_3_5 : PecaBealAte 20 3 3 5 :=
  chkT_correto (M := 6) (by norm_num) (by decide +kernel)

theorem beal_ate20_3_4_3 : PecaBealAte 20 3 4 3 :=
  chkT_correto (M := 55) (by norm_num) (by decide +kernel)

theorem beal_ate20_3_4_4 : PecaBealAte 20 3 4 4 :=
  chkT_correto (M := 20) (by norm_num) (by decide +kernel)

theorem beal_ate20_3_4_5 : PecaBealAte 20 3 4 5 :=
  chkT_correto (M := 11) (by norm_num) (by decide +kernel)

theorem beal_ate20_3_4_6 : PecaBealAte 20 3 4 6 :=
  chkT_correto (M := 7) (by norm_num) (by decide +kernel)

theorem beal_ate20_3_5_3 : PecaBealAte 20 3 5 3 :=
  chkT_correto (M := 147) (by norm_num) (by decide +kernel)

theorem beal_ate20_3_5_4 : PecaBealAte 20 3 5 4 :=
  chkT_correto (M := 42) (by norm_num) (by decide +kernel)

theorem beal_ate20_3_5_5 : PecaBealAte 20 3 5 5 :=
  chkT_correto (M := 20) (by norm_num) (by decide +kernel)

theorem beal_ate20_3_5_6 : PecaBealAte 20 3 5 6 :=
  chkT_correto (M := 12) (by norm_num) (by decide +kernel)

theorem beal_ate20_3_6_4 : PecaBealAte 20 3 6 4 :=
  chkT_correto (M := 89) (by norm_num) (by decide +kernel)

theorem beal_ate20_3_6_5 : PecaBealAte 20 3 6 5 :=
  chkT_correto (M := 36) (by norm_num) (by decide +kernel)

theorem beal_ate20_4_4_5 : PecaBealAte 20 4 4 5 :=
  chkT_correto (M := 12) (by norm_num) (by decide +kernel)

theorem beal_ate20_4_5_3 : PecaBealAte 20 4 5 3 :=
  chkT_correto (M := 149) (by norm_num) (by decide +kernel)

theorem beal_ate20_4_5_4 : PecaBealAte 20 4 5 4 :=
  chkT_correto (M := 42) (by norm_num) (by decide +kernel)

theorem beal_ate20_4_5_5 : PecaBealAte 20 4 5 5 :=
  chkT_correto (M := 20) (by norm_num) (by decide +kernel)

theorem beal_ate20_4_5_6 : PecaBealAte 20 4 5 6 :=
  chkT_correto (M := 12) (by norm_num) (by decide +kernel)

theorem beal_ate20_4_6_3 : PecaBealAte 20 4 6 3 :=
  chkT_correto (M := 400) (by norm_num) (by decide +kernel)

theorem beal_ate20_4_6_5 : PecaBealAte 20 4 6 5 :=
  chkT_correto (M := 36) (by norm_num) (by decide +kernel)

theorem beal_ate20_4_6_6 : PecaBealAte 20 4 6 6 :=
  chkT_correto (M := 20) (by norm_num) (by decide +kernel)

theorem beal_ate20_5_6_3 : PecaBealAte 20 5 6 3 :=
  chkT_correto (M := 406) (by norm_num) (by decide +kernel)

theorem beal_ate20_5_6_4 : PecaBealAte 20 5 6 4 :=
  chkT_correto (M := 90) (by norm_num) (by decide +kernel)

theorem beal_ate20_5_6_5 : PecaBealAte 20 5 6 5 :=
  chkT_correto (M := 36) (by norm_num) (by decide +kernel)

theorem beal_ate20_5_6_6 : PecaBealAte 20 5 6 6 :=
  chkT_correto (M := 20) (by norm_num) (by decide +kernel)

theorem beal_ate20_6_6_5 : PecaBealAte 20 6 6 5 :=
  chkT_correto (M := 41) (by norm_num) (by decide +kernel)

/-! ## Cadeia peça → folha para Beal -/

/-- A folha de Beal pelas peças com bases limitadas: o resíduo continua igual à folha. -/
theorem beal_iff_pecasAte :
    ATK.Oraculo.Coexistencia.ResiduoBeal ↔
      ∀ x y z, ATK.BealCompleto.ResidualFinal x y z → ∀ N, PecaBealAte N x y z :=
  forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
    imp_congr_right fun _ => pecaBeal_iff x y z

end ATK.Oraculo.Pecas

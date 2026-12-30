import ATK.Oraculo.Pecas20261229
import ATK.ForaDaLinha
import ATK.BSDRefinada
import ATK.LigacaoNS

/-!
# Oráculo: parâmetros exatos (29/12/2026)

Preenche, com o termo que prova cada valor, os parâmetros calculáveis das rodadas anteriores.

* **Beal, cota de bases.** `PecaBealAte 50 x y z` para os 56 triplos residuais com
  `3 ≤ x ≤ y ≤ 7` (e os simétricos). O verificador `chkR` usa a raiz inteira por bisseção e
  **confere** `r^z ≤ s < (r+1)^z` dentro do próprio booleano, então a correção não depende da
  bisseção (`chkR_correto`).
* **Funcionais de coexistência** (`R = 0 ⟺ folha`), definidos em Lean onde o modelo tem os campos:
  `R_RH` (zeros fora da reta), `R_Beal` (soluções coprimas residuais), `R_BSD₁` (diferença de postos)
  e `R_NS` (supremo da enstrofia). Os valores de `R_RH`, `R_Beal` e `R_NS` seguem abertos: cada
  igualdade `R = 0` é a folha.

Nenhuma folha fecha.
-/

open scoped ENNReal

namespace ATK.Oraculo.Parametros

open ATK.Oraculo.Pecas

/-! ## Beal: raiz inteira verificada -/

/-- Bisseção para a raiz inteira (só um palpite; a correção é conferida depois). -/
def bs (z s : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo else
      if ((lo + hi) / 2) ^ z ≤ s then bs z s f ((lo + hi) / 2) hi else bs z s f lo ((lo + hi) / 2)

def iroot (z s : ℕ) : ℕ := bs z s 64 0 (s + 1)

/-- Verificador: para cada `a, b ≤ N` coprimos, a raiz inteira `r` de `s = a^x + b^y` cumpre
`r^z ≤ s < (r+1)^z` e `r^z ≠ s`; então nenhum `c` tem `c^z = s`. -/
def chkR (N x y z : ℕ) : Bool :=
  (List.range (N+1)).all fun a => (List.range (N+1)).all fun b =>
    !(0 < a && 0 < b && Nat.gcd a b == 1) ||
    (let s := a ^ x + b ^ y
     let r := iroot z s
     decide (r ^ z ≤ s) && decide (s < (r + 1) ^ z) && r ^ z != s)

theorem chkR_correto {N x y z : ℕ} (h : chkR N x y z = true) : PecaBealAte N x y z := by
  intro a b c ha hb hc haN hbN hab he
  simp only [chkR, List.all_eq_true, List.mem_range] at h
  have h1 := h a (by omega) b (by omega)
  have hg : (0 < a && 0 < b && Nat.gcd a b == 1) = true := by
    simp [ha, hb, Nat.Coprime.gcd_eq_one hab]
  rw [hg] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq] at h1
  obtain ⟨⟨hlo, hhi⟩, hne⟩ := h1
  set r := iroot z (a ^ x + b ^ y)
  have hz : z ≠ 0 := by
    rintro rfl
    have := Nat.one_le_pow x a ha; have := Nat.one_le_pow y b hb
    rw [pow_zero] at he; omega
  rw [he] at hlo hhi hne
  have h1 : r ≤ c := (Nat.pow_le_pow_iff_left hz).mp hlo
  have h2 : c < r + 1 := (Nat.pow_lt_pow_iff_left hz).mp hhi
  exact hne (by rw [show r = c by omega])

theorem beal_ate50_3_3_4 : PecaBealAte 50 3 3 4 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_3_5 : PecaBealAte 50 3 3 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_3_7 : PecaBealAte 50 3 3 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_4_3 : PecaBealAte 50 3 4 3 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_4_4 : PecaBealAte 50 3 4 4 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_4_5 : PecaBealAte 50 3 4 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_4_6 : PecaBealAte 50 3 4 6 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_4_7 : PecaBealAte 50 3 4 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_5_3 : PecaBealAte 50 3 5 3 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_5_4 : PecaBealAte 50 3 5 4 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_5_5 : PecaBealAte 50 3 5 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_5_6 : PecaBealAte 50 3 5 6 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_5_7 : PecaBealAte 50 3 5 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_6_4 : PecaBealAte 50 3 6 4 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_6_5 : PecaBealAte 50 3 6 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_6_7 : PecaBealAte 50 3 6 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_7_3 : PecaBealAte 50 3 7 3 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_7_4 : PecaBealAte 50 3 7 4 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_7_5 : PecaBealAte 50 3 7 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_7_6 : PecaBealAte 50 3 7 6 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_3_7_7 : PecaBealAte 50 3 7 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_4_5 : PecaBealAte 50 4 4 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_4_7 : PecaBealAte 50 4 4 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_5_3 : PecaBealAte 50 4 5 3 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_5_4 : PecaBealAte 50 4 5 4 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_5_5 : PecaBealAte 50 4 5 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_5_6 : PecaBealAte 50 4 5 6 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_5_7 : PecaBealAte 50 4 5 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_6_3 : PecaBealAte 50 4 6 3 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_6_5 : PecaBealAte 50 4 6 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_6_6 : PecaBealAte 50 4 6 6 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_6_7 : PecaBealAte 50 4 6 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_7_3 : PecaBealAte 50 4 7 3 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_7_4 : PecaBealAte 50 4 7 4 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_7_5 : PecaBealAte 50 4 7 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_7_6 : PecaBealAte 50 4 7 6 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_4_7_7 : PecaBealAte 50 4 7 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_5_5_7 : PecaBealAte 50 5 5 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_5_6_3 : PecaBealAte 50 5 6 3 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_5_6_4 : PecaBealAte 50 5 6 4 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_5_6_5 : PecaBealAte 50 5 6 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_5_6_6 : PecaBealAte 50 5 6 6 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_5_6_7 : PecaBealAte 50 5 6 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_5_7_3 : PecaBealAte 50 5 7 3 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_5_7_4 : PecaBealAte 50 5 7 4 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_5_7_5 : PecaBealAte 50 5 7 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_5_7_6 : PecaBealAte 50 5 7 6 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_5_7_7 : PecaBealAte 50 5 7 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_6_6_5 : PecaBealAte 50 6 6 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_6_6_7 : PecaBealAte 50 6 6 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_6_7_3 : PecaBealAte 50 6 7 3 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_6_7_4 : PecaBealAte 50 6 7 4 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_6_7_5 : PecaBealAte 50 6 7 5 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_6_7_6 : PecaBealAte 50 6 7 6 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_6_7_7 : PecaBealAte 50 6 7 7 :=
  chkR_correto (by decide +kernel)

theorem beal_ate50_7_7_5 : PecaBealAte 50 7 7 5 :=
  chkR_correto (by decide +kernel)

/-! ## Funcionais de coexistência -/

/-- `R_RH`: quantos zeros fora da reta (em `ℝ≥0∞`). -/
noncomputable def R_RH : ℝ≥0∞ := ∑' _ : ATK.ForaDaLinha.ZeroFora, (1 : ℝ≥0∞)

theorem R_RH_eq_zero_iff : R_RH = 0 ↔ ATK.Termos.RH.produtorQ := by
  rw [ATK.Termos.RH.produtor_iff_empty]
  unfold R_RH
  rw [ENNReal.tsum_eq_zero]
  exact ⟨fun h => ⟨fun z => one_ne_zero (h z)⟩, fun h z => (h.false z).elim⟩

/-- Soluções coprimas nos expoentes residuais. -/
def SolResidual : Type :=
  {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ // 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧
    ATK.BealCompleto.ResidualFinal t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
    t.1 ^ t.2.2.2.1 + t.2.1 ^ t.2.2.2.2.1 = t.2.2.1 ^ t.2.2.2.2.2}

/-- `R_Beal = Σ 2^{-(a+b+c+x+y+z)}` sobre as soluções residuais. -/
noncomputable def R_Beal : ℝ≥0∞ :=
  ∑' t : SolResidual, (2⁻¹ : ℝ≥0∞) ^ (t.1.1 + t.1.2.1 + t.1.2.2.1 + t.1.2.2.2.1 +
    t.1.2.2.2.2.1 + t.1.2.2.2.2.2)

theorem R_Beal_eq_zero_iff : R_Beal = 0 ↔ ATK.BealCompleto.ExclusaoResidualFinal := by
  unfold R_Beal
  rw [ENNReal.tsum_eq_zero]
  constructor
  · intro h a b c x y z ha hb hc hR hab he
    have := h ⟨(a, b, c, x, y, z), ha, hb, hc, hR, hab, he⟩
    exact absurd this (pow_ne_zero _ (by simp))
  · rintro h ⟨⟨a, b, c, x, y, z⟩, ha, hb, hc, hR, hab, he⟩
    exact (h a b c x y z ha hb hc hR hab he).elim

/-- `R_BSD₁ E = (posto − posto analítico)²` no modelo completo. -/
noncomputable def R_BSD₁ (E : ATK.BSDRefinada.modeloCompleto.Curve) : ℤ :=
  ((ATK.BSDRefinada.modeloCompleto.rank E : ℤ) - ATK.BSDRefinada.modeloCompleto.analyticRank E) ^ 2

theorem R_BSD₁_eq_zero_iff (E : ATK.BSDRefinada.modeloCompleto.Curve) :
    R_BSD₁ E = 0 ↔
      ATK.BSDRefinada.modeloCompleto.rank E = ATK.BSDRefinada.modeloCompleto.analyticRank E := by
  unfold R_BSD₁; rw [sq_eq_zero_iff, sub_eq_zero]; exact_mod_cast Iff.rfl

theorem pecaB6_iff_R (E) : ATK.Oraculo.Coexistencia.PecaB6 ATK.BSDRefinada.modeloCompleto E ↔
    (ATK.BSDRefinada.modeloCompleto.analyticRank E ≤ 1 → R_BSD₁ E = 0) := by
  rw [R_BSD₁_eq_zero_iff]; rfl

theorem pecaO6_iff_R (E) : ATK.Oraculo.Coexistencia.PecaO6 ATK.BSDRefinada.modeloCompleto E ↔
    (2 ≤ ATK.BSDRefinada.modeloCompleto.analyticRank E → R_BSD₁ E = 0) := by
  rw [R_BSD₁_eq_zero_iff]; rfl

/-- `R_NS u₀ T = sup_{t ∈ [0,T)} enstrofia` (em `ℝ≥0∞`). -/
noncomputable def R_NS (u₀ : ATK.LigacaoNS.modeloNS.Data) (T : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Ico 0 T, ENNReal.ofReal (ATK.LigacaoNS.modeloNS.enstrophy u₀ t)

theorem limitada_iff_R_NS (u₀ : ATK.LigacaoNS.modeloNS.Data) (T : ℝ) :
    (∃ B : ℝ, ∀ t ∈ Set.Ico 0 T, ATK.LigacaoNS.modeloNS.enstrophy u₀ t ≤ B) ↔ R_NS u₀ T < ⊤ := by
  unfold R_NS
  constructor
  · rintro ⟨B, hB⟩
    refine lt_of_le_of_lt (iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal (hB t ht)) ENNReal.ofReal_lt_top
  · intro h
    refine ⟨(⨆ t ∈ Set.Ico 0 T, ENNReal.ofReal (ATK.LigacaoNS.modeloNS.enstrophy u₀ t)).toReal,
      fun t ht => ?_⟩
    have hle := le_iSup₂ (f := fun t (_ : t ∈ Set.Ico 0 T) =>
      ENNReal.ofReal (ATK.LigacaoNS.modeloNS.enstrophy u₀ t)) t ht
    calc ATK.LigacaoNS.modeloNS.enstrophy u₀ t
        ≤ (ENNReal.ofReal (ATK.LigacaoNS.modeloNS.enstrophy u₀ t)).toReal := by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
      _ ≤ _ := ENNReal.toReal_mono h.ne hle

end ATK.Oraculo.Parametros

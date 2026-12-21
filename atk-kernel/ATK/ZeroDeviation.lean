import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# ATK — Desvio máximo `M(T)` e passagem ao infinito (componente de `𝒞_RH`)

Proposta do titular (21/12/2026), formalizada **abstratamente** sobre um conjunto `Z ⊆ ℂ` de
zeros contidos na faixa `0 < Re < 1` (para os zeros não triviais de ζ, isso é a hipótese
`InStrip`; a ligação com `riemannZeta` fica como obrigação):

* `M(T) = sup {(Re ρ − 1/2)² : ρ ∈ Z, |Im ρ| ≤ T}`, com `0` incluído (abaixo do primeiro zero,
  `M(T) = 0`, sem NULL);
* `0 ≤ M(T) ≤ 1/4`, `M` monótona, `M_∞ = sup_n M(n)`;
* `(∀ T, M(T) = 0) → M_∞ = 0` e `M_∞ > 0 → ∃ T, M(T) > 0` (**testemunha finita**);
* `(∀ T, M(T) = 0) ⟺ todo ρ ∈ Z tem Re ρ = 1/2`.

Só `M_∞ ≤ 1/4` é registrado: `M_∞ < 1/4` não é conhecido (enunciado do tipo quase-RH).
-/

namespace ATK.ZeroDeviation

open Set

/-- Os desvios até a altura `T`, com `0` incluído. -/
def devs (Z : Set ℂ) (T : ℝ) : Set ℝ :=
  insert 0 {x | ∃ ρ ∈ Z, |ρ.im| ≤ T ∧ x = (ρ.re - 1 / 2) ^ 2}

/-- `M(T)`. -/
noncomputable def M (Z : Set ℂ) (T : ℝ) : ℝ := sSup (devs Z T)

/-- Zeros na faixa crítica aberta. -/
def InStrip (Z : Set ℂ) : Prop := ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1

theorem dev_le {ρ : ℂ} (h : 0 < ρ.re ∧ ρ.re < 1) : (ρ.re - 1 / 2) ^ 2 ≤ 1 / 4 := by
  nlinarith [mul_pos h.1 (sub_pos.mpr h.2)]

variable {Z : Set ℂ}

theorem devs_le (hZ : InStrip Z) (T : ℝ) : ∀ x ∈ devs Z T, x ≤ 1 / 4 := by
  intro x hx
  rcases hx with rfl | ⟨ρ, hρ, -, rfl⟩
  · norm_num
  · exact dev_le (hZ ρ hρ)

theorem bdd (hZ : InStrip Z) (T : ℝ) : BddAbove (devs Z T) := ⟨1 / 4, devs_le hZ T⟩

theorem M_nonneg (hZ : InStrip Z) (T : ℝ) : 0 ≤ M Z T :=
  le_csSup (bdd hZ T) (mem_insert 0 _)

theorem M_le (hZ : InStrip Z) (T : ℝ) : M Z T ≤ 1 / 4 :=
  csSup_le (insert_nonempty 0 _) (devs_le hZ T)

theorem devs_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : devs Z T₁ ⊆ devs Z T₂ := by
  intro x hx
  rcases hx with rfl | ⟨ρ, hρ, hT, rfl⟩
  · exact mem_insert 0 _
  · exact mem_insert_of_mem _ ⟨ρ, hρ, hT.trans h, rfl⟩

/-- Monotonicidade: `T₁ ≤ T₂ → M(T₁) ≤ M(T₂)`. -/
theorem M_mono (hZ : InStrip Z) {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : M Z T₁ ≤ M Z T₂ :=
  csSup_le_csSup (bdd hZ T₂) (insert_nonempty 0 _) (devs_mono h)

/-- `M_∞ = sup_n M(n)`. -/
noncomputable def Minf (Z : Set ℂ) : ℝ := ⨆ n : ℕ, M Z n

theorem Minf_le (hZ : InStrip Z) : Minf Z ≤ 1 / 4 :=
  ciSup_le fun n => M_le hZ n

/-- `(∀ T, M(T) = 0) → M_∞ = 0`. -/
theorem Minf_zero (h : ∀ T, M Z T = 0) : Minf Z = 0 := by
  unfold Minf
  simp [h]

/-- **Testemunha finita**: `M_∞ > 0 → ∃ T, M(T) > 0`. -/
theorem testemunha_finita (h : 0 < Minf Z) : ∃ n : ℕ, 0 < M Z n := by
  by_contra hc
  push_neg at hc
  have : Minf Z ≤ 0 := ciSup_le hc
  linarith

/-- `(∀ T, M(T) = 0) ⟺ todo ponto de Z está na linha crítica`. -/
theorem M_zero_iff_linha (hZ : InStrip Z) :
    (∀ T, M Z T = 0) ↔ ∀ ρ ∈ Z, ρ.re = 1 / 2 := by
  constructor
  · intro h ρ hρ
    have hle : (ρ.re - 1 / 2) ^ 2 ≤ M Z |ρ.im| :=
      le_csSup (bdd hZ _) (mem_insert_of_mem _ ⟨ρ, hρ, le_rfl, rfl⟩)
    rw [h] at hle
    have h0 : (ρ.re - 1 / 2) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    have : ρ.re - 1 / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    linarith
  · intro h T
    refine le_antisymm (csSup_le (insert_nonempty 0 _) ?_) (M_nonneg hZ T)
    intro x hx
    rcases hx with rfl | ⟨ρ, hρ, -, rfl⟩
    · exact le_rfl
    · rw [h ρ hρ]; norm_num

/-- Prova e refutação na mesma grandeza: `M_∞ = 0` (todos na linha) ou um ponto fora da
linha numa altura finita. -/
theorem fora_da_linha_de_Minf (hZ : InStrip Z) (h : 0 < Minf Z) : ∃ ρ ∈ Z, ρ.re ≠ 1 / 2 := by
  by_contra hc
  push_neg at hc
  have := Minf_zero ((M_zero_iff_linha hZ).mpr hc)
  linarith

end ATK.ZeroDeviation

#print axioms ATK.ZeroDeviation.M_mono
#print axioms ATK.ZeroDeviation.testemunha_finita
#print axioms ATK.ZeroDeviation.M_zero_iff_linha
#print axioms ATK.ZeroDeviation.fora_da_linha_de_Minf

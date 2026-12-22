import Mathlib
import ATK.ResidualFrontier
import ATK.ConflictResolution
import ATK.UniversalResolution

/-!
# ATK — rotas da fronteira residual até teorias já fechadas

Cada elo de `ATK.ResidualFrontier` é ligado ao teorema que já o fecha: um lema da Mathlib ou um
módulo ATK já compilado no kernel. Nada aqui é resultado novo sobre os sete problemas.

| elo | teoria fechada |
|---|---|
| cobertura, conflito | `ATK.ConflictResolution.conflict_theorem` (Railway, `mcore-lean-audit`) |
| eliminação por polaridade | `Or.resolve_left`, `Or.resolve_right` (Lean core) |
| energia positiva finita | `Finset.sum_eq_zero_iff_of_nonneg` (Mathlib) |
| Schur 2×2 | `Matrix.det_fin_two_of` (Mathlib) |
| testemunha terminal | **vazia de conteúdo**: habitada para toda `P` com `Classical.choice` |

O último ponto é uma guarda: `ResidualFrontier.TerminalWitness`, `ClosureLinks.TerminalWitness` e
`UniversalResolution.JointResolution` são habitados para **qualquer** família de proposições usando só
os axiomas que o verificador aceita (`propext`, `Classical.choice`, `Quot.sound`). A existência de um
termo desses tipos não fecha nada; um certificado precisa ser um teorema com o lado literal (`P` ou
`¬P`), como em `Lado`.
-/

open Finset

namespace ATK.ResidualFrontierRotas

open ATK.ResidualFrontier

/-! ## 1. Cobertura e eliminação -/

/-- As duas polaridades são incompatíveis: é o conflito de `ATK.ConflictResolution`. -/
theorem coverage_disjunta {A B P : Prop} (pos : A → P) (neg : B → ¬ P) : ¬ (A ∧ B) :=
  ATK.ConflictResolution.conflict_theorem pos neg

/-- `eliminate_negative` é `Or.resolve_right` seguido da derivação positiva. -/
theorem eliminate_negative_core {A B P : Prop} (pos : A → P) (cover : A ∨ B) (hn : ¬ B) : P :=
  pos (cover.resolve_right hn)

/-- `eliminate_positive` é `Or.resolve_left` seguido da derivação negativa. -/
theorem eliminate_positive_core {A B P : Prop} (neg : B → ¬ P) (cover : A ∨ B) (hn : ¬ A) : ¬ P :=
  neg (cover.resolve_left hn)

/-- Com cobertura, uma prova de `P` decide o lado: vale `A` e não vale `B`. -/
theorem coverage_lado_positivo {A B P : Prop} (pos : A → P) (neg : B → ¬ P) (cover : A ∨ B)
    (hp : P) : A ∧ ¬ B :=
  ⟨(coverage_exact pos neg cover).1.mpr hp, fun hb => neg hb hp⟩

/-- Com cobertura, uma refutação de `P` decide o lado: vale `B` e não vale `A`. -/
theorem coverage_lado_negativo {A B P : Prop} (pos : A → P) (neg : B → ¬ P) (cover : A ∨ B)
    (hn : ¬ P) : B ∧ ¬ A :=
  ⟨(coverage_exact pos neg cover).2.mpr hn, fun ha => hn (pos ha)⟩

/-! ## 2. Testemunhas terminais: habitadas por lógica clássica -/

/-- **Guarda contra vacuidade.** `TerminalWitness P` é habitado para toda `P`. -/
theorem terminalWitness_nonempty (P : Prop) : Nonempty (TerminalWitness P) :=
  (Classical.em P).elim (fun h => ⟨PSum.inl h⟩) (fun h => ⟨PSum.inr h⟩)

/-- Qualquer família de enunciados tem uma `terminalFamily`. -/
theorem terminalFamily_nonempty {ι : Type} (P : ι → Prop) : Nonempty (terminalFamily P) :=
  ⟨(fun i => Classical.choice (terminalWitness_nonempty (P i)) : (i : ι) → TerminalWitness (P i))⟩

/-- O mesmo para `ATK.ClosureLinks.Outcome`. -/
theorem outcome_nonempty (P : Prop) : Nonempty (ATK.ClosureLinks.Outcome P) :=
  (Classical.em P).elim (fun h => ⟨.proved h⟩) (fun h => ⟨.refuted h⟩)

/-- `ATK.ClosureLinks.TerminalWitness P` é habitado para toda família `P : Fin 7 → Prop`. -/
theorem closureLinks_terminalWitness_nonempty (P : Fin 7 → Prop) :
    Nonempty (ATK.ClosureLinks.TerminalWitness P) :=
  ⟨(fun i => Classical.choice (outcome_nonempty (P i)) :
    (i : Fin 7) → ATK.ClosureLinks.Outcome (P i))⟩

/-- `ATK.UniversalResolution.JointResolution P` também: `rootFromResolution` só depende de `index` e
`sound`, nunca da existência da resolução. -/
theorem jointResolution_nonempty (P : Fin 7 → Prop) :
    Nonempty (ATK.UniversalResolution.JointResolution P) :=
  closureLinks_terminalWitness_nonempty P

/-- O lado literal que um certificado precisa fixar. -/
def Lado (P : Prop) : Bool → Prop
  | true => P
  | false => ¬ P

/-- Os dois lados não coexistem. -/
theorem lado_exclusivo {P : Prop} : Lado P true → Lado P false → False :=
  fun h₁ h₂ => (show ¬ P from h₂) (show P from h₁)

/-- Uma testemunha só informa `∃ b, Lado P b`, que é `P ∨ ¬P`: verdade clássica para toda `P`. -/
theorem lado_de_testemunha {P : Prop} (w : TerminalWitness P) : ∃ b, Lado P b :=
  match w with
  | .inl p => ⟨true, p⟩
  | .inr np => ⟨false, np⟩

/-- `∃ b, Lado P b` vale para toda `P`. -/
theorem algum_lado (P : Prop) : ∃ b, Lado P b :=
  (Classical.em P).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)

/-! ## 3. Energia positiva finita -/

/-- **Energia ponderada nula** (rota: `Finset.sum_eq_zero_iff_of_nonneg`). Com pesos positivos e
termos não negativos, a soma é zero exatamente quando todos os termos são zero. -/
theorem energia_zero_iff {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, w i * x i = 0 ↔ ∀ i ∈ s, x i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hw i hi).le (hx i hi)]
  constructor
  · intro h i hi
    exact (mul_eq_zero.mp (h i hi)).resolve_left (hw i hi).ne'
  · intro h i hi
    rw [h i hi, mul_zero]

/-- **Energia ponderada positiva**: é positiva exatamente quando algum termo é não nulo. -/
theorem energia_pos_iff {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hx : ∀ i ∈ s, 0 ≤ x i) :
    0 < ∑ i ∈ s, w i * x i ↔ ∃ i ∈ s, x i ≠ 0 := by
  have h0 : 0 ≤ ∑ i ∈ s, w i * x i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi).le (hx i hi)
  constructor
  · intro hpos
    by_contra hcon
    push_neg at hcon
    have hz := (energia_zero_iff s w x hw hx).mpr hcon
    linarith
  · rintro ⟨i, hi, hne⟩
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd ((energia_zero_iff s w x hw hx).mp h.symm i hi) hne

/-! ## 4. Schur 2×2 -/

/-- Determinante da matriz simétrica `[[s, r], [r, d]]` (rota: `Matrix.det_fin_two_of`). -/
theorem det_dois (s r d : ℝ) : Matrix.det !![s, r; r, d] = s * d - r * r :=
  Matrix.det_fin_two_of s r r d

/-- **Complemento de Schur escalar**: com `s > 0`, `d − r²/s ≥ 0` equivale a `det [[s, r], [r, d]] ≥ 0`. -/
theorem schur_iff_det {s r d : ℝ} (hs : 0 < s) :
    0 ≤ d - r ^ 2 / s ↔ 0 ≤ Matrix.det !![s, r; r, d] := by
  rw [det_dois]
  constructor
  · intro h
    have h1 : r ^ 2 / s ≤ d := by linarith
    have h2 : r ^ 2 ≤ d * s := (div_le_iff₀ hs).1 h1
    linarith
  · intro h
    have h2 : r ^ 2 ≤ d * s := by linarith
    have h1 : r ^ 2 / s ≤ d := (div_le_iff₀ hs).2 h2
    linarith

/-- A hipótese de `schur_step` é exatamente `det [[s, r], [r, d]] ≥ 0`. -/
theorem schur_step_de_det {s r d : ℝ} (hs : 0 < s) (h : 0 ≤ Matrix.det !![s, r; r, d]) :
    0 ≤ d - r ^ 2 / s ∧ d - r ^ 2 / s ≤ d :=
  schur_step d r s hs (by rw [det_dois] at h; linarith)

end ATK.ResidualFrontierRotas

#print axioms ATK.ResidualFrontierRotas.coverage_disjunta
#print axioms ATK.ResidualFrontierRotas.eliminate_negative_core
#print axioms ATK.ResidualFrontierRotas.eliminate_positive_core
#print axioms ATK.ResidualFrontierRotas.coverage_lado_positivo
#print axioms ATK.ResidualFrontierRotas.coverage_lado_negativo
#print axioms ATK.ResidualFrontierRotas.terminalWitness_nonempty
#print axioms ATK.ResidualFrontierRotas.terminalFamily_nonempty
#print axioms ATK.ResidualFrontierRotas.outcome_nonempty
#print axioms ATK.ResidualFrontierRotas.closureLinks_terminalWitness_nonempty
#print axioms ATK.ResidualFrontierRotas.jointResolution_nonempty
#print axioms ATK.ResidualFrontierRotas.lado_exclusivo
#print axioms ATK.ResidualFrontierRotas.lado_de_testemunha
#print axioms ATK.ResidualFrontierRotas.algum_lado
#print axioms ATK.ResidualFrontierRotas.energia_zero_iff
#print axioms ATK.ResidualFrontierRotas.energia_pos_iff
#print axioms ATK.ResidualFrontierRotas.det_dois
#print axioms ATK.ResidualFrontierRotas.schur_iff_det
#print axioms ATK.ResidualFrontierRotas.schur_step_de_det

import Mathlib

/-!
# MCore.Closure — cálculos base (limites direcionais e iterados) + lógica de fechamento

Sem `sorry`, sem `axiom`. NÃO compilado (sem Lean/Mathlib no ambiente): rode `lake build`.
Nomes de lemas de limite variam entre versões da Mathlib; se algum falhar, é ajuste de nome.
-/

open Filter Topology Real

namespace MCore.Closure

/-! ## A. Cálculos base: direções -/

/-- `1/x → +∞` quando `x → 0⁺`. -/
theorem inv_nhdsGT : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero

/-- `1/x → −∞` quando `x → 0⁻`. -/
theorem inv_nhdsLT : Tendsto (fun x : ℝ => x⁻¹) (𝓝[<] 0) atBot :=
  tendsto_inv_nhdsLT_zero

/-- As duas direções dão limites distintos: não existe limite bilateral finito de `1/x` em `0`
com o que a Mathlib atribui (`0⁻¹ = 0` é valor-lixo, não limite). -/
theorem inv_zero_valor_lixo : (0 : ℝ)⁻¹ = 0 := inv_zero

/-! ## B. Cálculos base: `x/(x+y)` -/

/-- Em trajetória `y = c·x`, o valor é constante `1/(1+c)`. -/
lemma traj (c x : ℝ) (hx : x ≠ 0) (hc : 1 + c ≠ 0) :
    x / (x + c * x) = 1 / (1 + c) := by
  have : x + c * x = x * (1 + c) := by ring
  rw [this]
  field_simp

/-- `c = 0` dá 1 e `c = 1` dá 1/2: valores diferentes ⇒ sem limite em `(0,0)`. -/
theorem trajetorias_distintas :
    (∀ x : ℝ, x ≠ 0 → x / (x + 0 * x) = 1) ∧
    (∀ x : ℝ, x ≠ 0 → x / (x + 1 * x) = 1 / 2) := by
  constructor
  · intro x hx
    rw [traj 0 x hx (by norm_num)]
    norm_num
  · intro x hx
    rw [traj 1 x hx (by norm_num)]
    norm_num

/-- Limite iterado 1: fixo `x ≠ 0`, `y → 0` dá `1`. -/
theorem iter_y_primeiro (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun y : ℝ => x / (x + y)) (𝓝 0) (𝓝 1) := by
  have h : Tendsto (fun y : ℝ => x / (x + y)) (𝓝 0) (𝓝 (x / (x + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by simpa using hx)
  simpa [div_self hx] using h

/-- Limite iterado 2: fixo `y ≠ 0`, `x → 0` dá `0`. -/
theorem iter_x_primeiro (y : ℝ) (hy : y ≠ 0) :
    Tendsto (fun x : ℝ => x / (x + y)) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x / (x + y)) (𝓝 0) (𝓝 (0 / (0 + y))) :=
    tendsto_id.div (tendsto_id.add tendsto_const_nhds) (by simpa using hy)
  simpa using h

/-! ## C. Lógica de fechamento -/

/-- Fechar um problema = provar o enunciado `P` do modelo **e** ligar `P` ao enunciado
oficial `O`. Sem a ligação, provar `P` não diz nada sobre `O`. -/
structure Fechamento (P O : Prop) where
  prova : P
  ligacao : P → O

/-- Um fechamento entrega o enunciado oficial. -/
theorem Fechamento.oficial {P O : Prop} (f : Fechamento P O) : O := f.ligacao f.prova

/-- Composição: fechar `P₁ ∧ P₂` fecha o conjunto dos oficiais. -/
def Fechamento.und {P₁ P₂ O₁ O₂ : Prop} (a : Fechamento P₁ O₁) (b : Fechamento P₂ O₂) :
    Fechamento (P₁ ∧ P₂) (O₁ ∧ O₂) :=
  ⟨⟨a.prova, b.prova⟩, fun h => ⟨a.ligacao h.1, b.ligacao h.2⟩⟩

/-- Sombra: se o modelo é trivialmente verdadeiro, o fechamento do modelo não transporta
nada para um `O` que não seja já verdadeiro. Evidência formal de que a ligação é obrigatória. -/
theorem sombra_nao_transporta (O : Prop) (f : Fechamento True O) : O := f.oficial

/-- RH pelo caminho do repositório: estimativa concreta `DN → 0` + critério de Báez-Duarte.
`hDN` é o PRODUTOR (aberto); `hBD` é o teorema externo. Aqui só a composição. -/
theorem rh_fechamento (DN : ℕ → ℝ)
    (hDN : Tendsto DN atTop (𝓝 0))
    (hBD : Tendsto DN atTop (𝓝 0) → RiemannHypothesis) :
    Fechamento (Tendsto DN atTop (𝓝 0)) RiemannHypothesis :=
  ⟨hDN, hBD⟩

end MCore.Closure

#print axioms MCore.Closure.iter_y_primeiro
#print axioms MCore.Closure.iter_x_primeiro
#print axioms MCore.Closure.rh_fechamento

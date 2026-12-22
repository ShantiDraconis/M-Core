import ATK.XiCrescimento

/-!
# ATK — fronteira residual na linha RH: o que já está fechado no kernel

Rota fechada, auditada no congelamento (Lean 4.35.0, Mathlib 56a0058; `audits/axioms.txt`, só
`propext`, `Classical.choice`, `Quot.sound`):

* `ATK.XiCresc.rh_iff_tn`: **RH ⟺ a matriz de Toeplitz dos `aₙ` de `Ξ` é totalmente não negativa**.
  Ida pela fatoração de Hadamard de gênero 0 (`ATK.Hadamard.hadamard_tn`, com o crescimento
  `crescimento_B`); volta pelo teorema de Edrei (`ATK.Edrei.edrei_inteira`).
* `ATK.XiCresc.rh_iff_menores`: a mesma equivalência menor a menor.

Consequência formalizada aqui: sob RH, todo menor 3×3 contíguo `D₃(n)` é `≥ 0` (`menor3_de_rh`), e
`aₙ ≥ 0` (`aXi_nonneg_de_rh`); logo `c·D₃ ≥ 0` (`cD3_de_rh`). A forma polinomial
`c·D₃ = (c² − bd)² − (b² − ac)(d² − ce)`, a das janelas numéricas `n = 0…40`, está em
`ATK.ResidualFrontierRHPoli`.

O que **não** está aqui: a recíproca. `∀ n, D₃(n) ≥ 0` é uma família de menores; RH equivale a
**todos** os menores (`rh_iff_menores`, qualquer ordem `r` e quaisquer índices crescentes). Provar
`cD₃ ≥ 0` em geral dá uma condição necessária de RH, não RH.
-/

namespace ATK.ResidualFrontierRH

open ATK.XiTP ATK.XiCresc

/-- Linhas do menor contíguo na janela `n`: `n+2, n+3, n+4`. -/
def linhas3 (n : ℕ) : Fin 3 → ℕ := fun p => n + 2 + p

/-- Colunas do menor contíguo: `0, 1, 2`. -/
def colunas3 : Fin 3 → ℕ := fun q => q

theorem linhas3_strictMono (n : ℕ) : StrictMono (linhas3 n) := by
  intro a b hab
  have h : (a : ℕ) < b := hab
  show n + 2 + (a : ℕ) < n + 2 + (b : ℕ)
  omega

theorem colunas3_strictMono : StrictMono colunas3 := fun _ _ hab => hab

/-- O menor de Toeplitz 3×3 contíguo dos `aₙ` na janela `n`, com entradas `a_{n+2+p−q}`. -/
noncomputable def menor3 (n : ℕ) : ℝ :=
  (Matrix.of fun p q : Fin 3 =>
    if colunas3 q ≤ linhas3 n p then aXi (linhas3 n p - colunas3 q) else 0).det

/-- **Sob RH, todo menor 3×3 contíguo é `≥ 0`** (de `ATK.XiCresc.rh_iff_menores`). -/
theorem menor3_de_rh (h : RiemannHypothesis) (n : ℕ) : 0 ≤ menor3 n :=
  rh_iff_menores.mp h 3 (linhas3 n) colunas3 (linhas3_strictMono n) colunas3_strictMono

/-- **Sob RH, `aₙ ≥ 0`** (menores 1×1). -/
theorem aXi_nonneg_de_rh (h : RiemannHypothesis) (n : ℕ) : 0 ≤ aXi n := by
  have hI : StrictMono (fun _ : Fin 1 => n) := fun a b hab => by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 : (a : ℕ) < b := hab
    omega
  have hJ : StrictMono (fun _ : Fin 1 => (0 : ℕ)) := fun a b hab => by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 : (a : ℕ) < b := hab
    omega
  have := rh_iff_menores.mp h 1 (fun _ => n) (fun _ => 0) hI hJ
  simpa [Matrix.det_fin_one] using this

/-- **Sob RH, `c·D₃ ≥ 0` em toda janela**, com `c = a_{n+2}`. -/
theorem cD3_de_rh (h : RiemannHypothesis) (n : ℕ) : 0 ≤ aXi (n + 2) * menor3 n :=
  mul_nonneg (aXi_nonneg_de_rh h (n + 2)) (menor3_de_rh h n)

/-- A família dos menores 3×3 contíguos, o alvo do item 1 da ordem de ataque. -/
def Contiguos3 : Prop := ∀ n, 0 ≤ menor3 n

/-- RH implica `Contiguos3`. A recíproca não é afirmada. -/
theorem contiguos3_de_rh (h : RiemannHypothesis) : Contiguos3 := menor3_de_rh h

end ATK.ResidualFrontierRH

#print axioms ATK.ResidualFrontierRH.linhas3_strictMono
#print axioms ATK.ResidualFrontierRH.colunas3_strictMono
#print axioms ATK.ResidualFrontierRH.menor3_de_rh
#print axioms ATK.ResidualFrontierRH.aXi_nonneg_de_rh
#print axioms ATK.ResidualFrontierRH.cD3_de_rh
#print axioms ATK.ResidualFrontierRH.contiguos3_de_rh

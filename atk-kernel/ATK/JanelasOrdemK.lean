import ATK.ObligationChains

/-!
# Elo RH.3 em ordem `k ≥ 4`: janelas de Toeplitz dos coeficientes de `Ξ`

`janelaK k n` é a janela `k×k` contígua `(a_{n+k-1+i-j})`; para `k = 3` é `ObligationChains.janela`.
É um menor da Toeplitz `toep aXi` (`janelaK_eq_submatrix`), logo:

* lado prova: TN (RH.1) ⇒ `det (janelaK k n) ≥ 0` para todo `k, n` (`tn_janelaK`);
* lado refutação: com a ponte RH.2, uma janela negativa de qualquer ordem refuta RH
  (`nao_rh_de_janelaK`).

`RH_CDk k` é o elo aberto de ordem `k`. Observado (CONVERGING, não prova):
`numerics/xi_janelas_ordem4_6.json`, janelas de ordem 4, 5 e 6 positivas em `n = 0, …, 40`, e
3000 menores gerais de ordem 4 com índices `< 24` sem negativo. Pelo contraexemplo
`ATK.RHCD3Insuficiente`, a ordem 3 sozinha não basta. Para sequências quaisquer, PF_k não implica
PF_{k+1} em nenhuma ordem (Karlin; não formalizado aqui), então a rota precisa de todas as ordens
(que é RH.1) ou da estrutura de `Ξ`.
-/

open ATK.ToeplitzTN (toep)

namespace ATK.JanelasOrdemK

/-- Janela `k×k` contígua a partir de `n`. -/
noncomputable def janelaK (k n : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ATK.XiTP.aXi (n + k - 1 + i - j)

theorem janelaK_eq_submatrix (k n : ℕ) :
    janelaK k n = (toep ATK.XiTP.aXi).submatrix (fun i : Fin k => n + k - 1 + (i : ℕ)) (fun j : Fin k => (j : ℕ)) := by
  ext i j
  have hj : (j : ℕ) ≤ n + k - 1 + i := by have := j.isLt; omega
  simp [janelaK, toep, hj]

theorem linhas_mono (k n : ℕ) : StrictMono (fun i : Fin k => n + k - 1 + (i : ℕ)) :=
  fun a b h => by simp only; omega

theorem colunas_mono (k : ℕ) : StrictMono (fun j : Fin k => (j : ℕ)) := fun _ _ h => h

/-- Lado prova: TN ⇒ toda janela de toda ordem tem determinante `≥ 0`. -/
theorem tn_janelaK (h : ATK.ObligationChains.RH_TN) (k n : ℕ) : 0 ≤ (janelaK k n).det := by
  rw [janelaK_eq_submatrix]
  exact h (linhas_mono k n) (colunas_mono k)

/-- Lado refutação: com RH.2, uma janela negativa de qualquer ordem refuta RH. -/
theorem nao_rh_de_janelaK (hE : ATK.ObligationChains.RH_Edrei) (k n : ℕ)
    (hneg : (janelaK k n).det < 0) : ¬ RiemannHypothesis :=
  fun hRH => absurd (tn_janelaK (hE hRH) k n) (not_le.mpr hneg)

/-- Uma janela negativa de qualquer ordem refuta RH, sem hipótese (RH.2 fechado por
`ATK.XiCresc.tn_de_rh`). -/
theorem nao_rh_de_janelaK_incond (k n : ℕ) (hneg : (janelaK k n).det < 0) : ¬ RiemannHypothesis :=
  nao_rh_de_janelaK ATK.ObligationChains.rh_edrei k n hneg

/-- Elo aberto de ordem `k` (PROOF_REQUIRED). -/
def RH_CDk (k : ℕ) : Prop := ∀ n, 0 ≤ (janelaK k n).det

theorem rh_cdk_de_tn (h : ATK.ObligationChains.RH_TN) (k : ℕ) : RH_CDk k := tn_janelaK h k

end ATK.JanelasOrdemK

#print axioms ATK.JanelasOrdemK.janelaK_eq_submatrix
#print axioms ATK.JanelasOrdemK.tn_janelaK
#print axioms ATK.JanelasOrdemK.nao_rh_de_janelaK
#print axioms ATK.JanelasOrdemK.nao_rh_de_janelaK_incond
#print axioms ATK.JanelasOrdemK.rh_cdk_de_tn

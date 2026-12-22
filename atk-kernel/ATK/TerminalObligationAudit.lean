import ATK.FinalRootClayBeal
import ATK.ParameterCertificate
import ATK.ConvergenceLedger
import ATK.YMOsterwalderSchrader
import ATK.HodgeAnalitico
import ATK.BealUniforme
import ATK.BealCaixasReflexao
import ATK.ElosFortalecidos
import ATK.JanelasOrdemK
import ATK.RHCD3Insuficiente

namespace MCore.Terminal
def TerminalWitness (P : Prop) : Type := PSum P (¬ P)
def FINAL_ROOT_CLASSICAL (P : Fin 7 → Prop) : Type :=
  (i : Fin 7) → TerminalWitness (P i)

-- Assembly only; no witness is asserted.
def assemble (P : Fin 7 → Prop)
    (w : (i : Fin 7) → TerminalWitness (P i)) :
    FINAL_ROOT_CLASSICAL P := w

abbrev CandidateObligations (C : ATK.HodgeOficial.ConstrucoesHodge) :=
  ATK.FinalRootClayBeal.ObrigacoesNovas C
abbrev CandidateKnown (C : ATK.HodgeOficial.ConstrucoesHodge) :=
  ATK.FinalRootClayBeal.TeoremasConhecidos C


/-! ## As sete obrigações terminais sobre os enunciados existentes

`w_i : TerminalWitness (Pᵢ)`, com `Pᵢ` o enunciado de `ATK.EnunciadosOficiais`. Nenhum `w_i` é
construído aqui: cada um fica como obrigação nomeada em `PROOF_REQUIRED`. Hodge e YM dependem de
construções que a Mathlib não tem (`ConstrucoesHodge`, `Correspondencia`); para eles a obrigação
anterior é `WITNESS_REQUIRED` das construções genuínas, porque com construções degeneradas o
enunciado muda (`ATK.HodgeOficial.hodge_cl_zero_iff`). -/

open ATK.ConvergenceLedger in
/-- Os sete enunciados, na ordem RH, P vs NP, NS, YM, BSD, Hodge, Beal. -/
def seteEnunciados (C : ATK.HodgeOficial.ConstrucoesHodge)
    (Corr : ATK.EnunciadosOficiais.Correspondencia) : Fin 7 → Prop :=
  ![ATK.EnunciadosOficiais.RH, ATK.EnunciadosOficiais.PNP, ATK.EnunciadosOficiais.NS,
    ATK.EnunciadosOficiais.YM Corr, ATK.EnunciadosOficiais.BSD,
    ATK.EnunciadosOficiais.Hodge C, ATK.EnunciadosOficiais.Beal]

/-- O alvo clássico sobre os sete enunciados. -/
abbrev FINAL_ROOT_SETE (C : ATK.HodgeOficial.ConstrucoesHodge)
    (Corr : ATK.EnunciadosOficiais.Correspondencia) : Type :=
  FINAL_ROOT_CLASSICAL (seteEnunciados C Corr)

/-- Os sete enunciados com YM na forma de Osterwalder–Schrader (`ATK.YMOS.YM_OS`), decisão de
enunciado do titular em 22/12/2026. -/
def seteEnunciadosOS (C : ATK.HodgeOficial.ConstrucoesHodge) : Fin 7 → Prop :=
  ![ATK.EnunciadosOficiais.RH, ATK.EnunciadosOficiais.PNP, ATK.EnunciadosOficiais.NS,
    ATK.YMOS.YM_OS, ATK.EnunciadosOficiais.BSD,
    ATK.EnunciadosOficiais.Hodge C, ATK.EnunciadosOficiais.Beal]

/-- O alvo clássico com YM na forma OS. -/
abbrev FINAL_ROOT_SETE_OS (C : ATK.HodgeOficial.ConstrucoesHodge) : Type :=
  FINAL_ROOT_CLASSICAL (seteEnunciadosOS C)

/-- Uma obrigação terminal: nome do `w_i`, estado, se o enunciado é fiel sem dados externos,
e o que falta antes do `w_i`. -/
structure ObrigacaoTerminal where
  nome : String
  estado : ATK.ConvergenceLedger.ObState
  enunciadoFiel : Bool
  falta : List String

open ATK.ConvergenceLedger.ObState in
/-- Registro das sete obrigações (inventário de 22/12/2026). -/
def obrigacoes : Fin 7 → ObrigacaoTerminal :=
  ![⟨"w_RH", PROOF_REQUIRED, true,
      ["prova de RiemannHypothesis ou zero fora da linha",
       "RH.1 TN (equivalente a RH); RH.2 fechado (ATK.XiCresc.tn_de_rh; sem gênero refutado); RH.3 só ordem 3 refutado; RH.4 finito refutado"]⟩,
    ⟨"w_PNP", PROOF_REQUIRED, true, ["separação classeP ≠ classeNP ou igualdade"]⟩,
    ⟨"w_NS", PROOF_REQUIRED, true,
      ["enunciado (A) do Clay; ¬(A) é (C); (B)/(D) periódicos fora deste alvo"]⟩,
    ⟨"w_YM", PROOF_REQUIRED, true,
      ["YM_OS: limite contínuo de Wilson, OS0–OS3, não gaussiana, lacuna euclidiana Δ > 0",
       "ponte OS → Wightman (YMNucleo) PROOF_REQUIRED"]⟩,
    ⟨"w_BSD", PROOF_REQUIRED, true, ["posto (Clay) e fórmula refinada"]⟩,
    ⟨"w_Hodge", WITNESS_REQUIRED, false,
      ["X(ℂ) a partir do ideal: compacto, Hausdorff (HodgeAnalitico); ℙᴺ(ℂ) variedade complexa (HodgeCartas)",
       "falta ponte esquema ↔ ideal e X(ℂ) como subvariedade complexa",
       "de Rham e decomposição de Hodge", "classe de ciclo"]⟩,
    ⟨"w_Beal", PROOF_REQUIRED, true,
      ["lei uniforme fechada para 3 ∣ mdc ou 4 ∣ mdc dos expoentes (BealUniforme)",
       "caixa 10 no kernel; falta o resto dos expoentes ou contraexemplo"]⟩]

/-- Nenhuma obrigação está fechada: nenhum estado é `CLOSED_MATH`. -/
theorem nenhuma_fechada : ∀ i, (obrigacoes i).estado ≠ ATK.ConvergenceLedger.ObState.CLOSED_MATH := by
  decide

/-- Seis enunciados são fiéis sem dados externos (RH, PNP, NS, YM na forma OS, BSD, Beal);
Hodge ainda depende das construções. -/
theorem seis_fieis : (List.finRange 7).countP (fun i => (obrigacoes i).enunciadoFiel) = 6 := by
  decide

open Classical in
/-- O tipo sozinho não certifica nada: é habitado classicamente para quaisquer enunciados. -/
theorem final_root_sete_classico (C : ATK.HodgeOficial.ConstrucoesHodge)
    (Corr : ATK.EnunciadosOficiais.Correspondencia) : Nonempty (FINAL_ROOT_SETE C Corr) :=
  ⟨fun i => if h : seteEnunciados C Corr i then .inl h else .inr h⟩

/-- Montagem: um termo de `FINAL_ROOT_SETE` exige os sete `w_i` explícitos. -/
def assembleSete (C : ATK.HodgeOficial.ConstrucoesHodge)
    (Corr : ATK.EnunciadosOficiais.Correspondencia)
    (w : (i : Fin 7) → TerminalWitness (seteEnunciados C Corr i)) : FINAL_ROOT_SETE C Corr :=
  assemble _ w

-- These are existing conditional routes, not frozen faithful statements.
#print ATK.EnunciadosOficiais.RH
#print ATK.EnunciadosOficiais.Beal
#print ATK.EnunciadosOficiais.NS
#print ATK.EnunciadosOficiais.PNP
#print ATK.LigacaoBSD.ClayBSD
#print ATK.EnunciadosOficiais.Hodge
#print ATK.YMOficial.YMNucleo
#print CandidateObligations
#print CandidateKnown
#print axioms assemble
#print axioms assembleSete
#print axioms nenhuma_fechada
#print axioms seis_fieis
#print axioms final_root_sete_classico
#print axioms ATK.FinalRootClayBeal.fecha
end MCore.Terminal

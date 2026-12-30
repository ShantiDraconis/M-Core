import ATK.YMFidelidade
import ATK.GeneratingLaws.ResidualWitnesses

/-!
# Especificação dos dez livros com a fidelidade de `Y`

`ATK.GeneratingLaws.ResidualWitnesses H Y` deixa `Y : L5` livre, e com `Y := modeloVacuo` os livros
W09 (`LRQ`) e W10 (`LELE`) valem trivialmente. `TestemunhasFieis` exige também `FielL5 Y`; com isso
as testemunhas dão o enunciado oficial `YMNucleo`, e o modelo do vácuo só entra se `YMNucleo` já
estiver provado (`ATK.YMFidelidade.fiel_vacuo_iff`).

A fidelidade de `H : L3` (Hodge) continua pendente: exige as construções de
`ATK.HodgeOficial.ConstrucoesHodge`, ausentes da Mathlib.
-/

namespace ATK.YMFidelidade

/-- O furo: com o modelo do vácuo, W09 e W10 valem sem nenhuma prova. -/
theorem livros_ym_no_vacuo :
    ATK.GeneratingLaws.LRQ ATK.F1YM.modeloVacuo ∧ ATK.GeneratingLaws.LELE ATK.F1YM.modeloVacuo :=
  ⟨ATK.F1YM.vale_no_vacuo.2.1, ATK.F1YM.vale_no_vacuo.1⟩

/-- **Especificação corrigida**: as dez testemunhas mais a fidelidade do modelo de Yang–Mills. -/
structure TestemunhasFieis (H : ATK.Termos.Ligacoes.L3) (Y : ATK.Termos.Ligacoes.L5) : Prop where
  w : ATK.GeneratingLaws.ResidualWitnesses H Y
  fielY : FielL5 Y

/-- As testemunhas fiéis dão o enunciado oficial de Yang–Mills. -/
theorem nucleo_de_testemunhas {H : ATK.Termos.Ligacoes.L3} {Y : ATK.Termos.Ligacoes.L5}
    (t : TestemunhasFieis H Y) : ATK.YMOficial.YMNucleo :=
  nucleo_de_fiel t.fielY t.w.w09 t.w.w10

/-- Raiz a partir das testemunhas fiéis, junto com o enunciado oficial de Yang–Mills. -/
theorem raiz_de_testemunhas_fieis {H : ATK.Termos.Ligacoes.L3} {Y : ATK.Termos.Ligacoes.L5}
    (t : TestemunhasFieis H Y) (rh : ATK.Termos.RH.produtorQ) :
    ATK.FinalRoot.Raiz (ATK.GeneratingLaws.concreteModels H Y) ∧ ATK.YMOficial.YMNucleo :=
  ⟨ATK.GeneratingLaws.rootFromWitnesses t.w rh, nucleo_de_testemunhas t⟩

end ATK.YMFidelidade

#print axioms ATK.YMFidelidade.livros_ym_no_vacuo
#print axioms ATK.YMFidelidade.nucleo_de_testemunhas
#print axioms ATK.YMFidelidade.raiz_de_testemunhas_fieis

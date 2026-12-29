import ATK.FinalRootSpec
import ATK.TerminalReductionDelta

/-!
# Folhas abertas do FINAL_ROOT real, segundo o oráculo (29/12/2026)

Saída `.lean` de `atk-kernel/mcnf/oraculo_arvore.py`. Dos 14 campos de `ATK.ClosedMathReal.Lacunas H Y`,
o caminho já fornece 3: `nsB3` (`ATK.NSCriterio.criterio`), `mordellWeil` (`ATK.MordellWeilGeral.mordellWeil`)
e `modularidade`, que se reduz a `bsdO7` (`ATK.BSDContinuationBound.modularidade_of_refined`). Restam 11 folhas.
`alvo_de_folhas` é a cadeia exata que o kernel aceita: as 11 folhas implicam o alvo real.
Nada aqui prova uma folha; o arquivo só fixa o que falta.
-/

namespace ATK.Oraculo

open ATK.Termos

/-- As 11 folhas abertas, na ordem dos campos de `Lacunas`. -/
structure FolhasAbertas (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop where
  rh : RH.produtor
  beal : Beal.produtor
  nsO3 : NS.produtorO3 ATK.LigacaoNS.modeloNS
  pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdO6 : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdO7 : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  hodgeB5 : Hodge.ponteB5 H
  hodgeO5 : Hodge.produtorO5 H
  ymB7 : YM.ponteB7 Y
  ymO8 : YM.produtorO8 Y

/-- Cadeia exata: as 11 folhas dão as 14 lacunas. -/
theorem lacunas_de_folhas {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (f : FolhasAbertas H Y) :
    ATK.ClosedMathReal.Lacunas H Y where
  rh := f.rh
  beal := f.beal
  nsO3 := f.nsO3
  pnp := f.pnp
  modularidade := ATK.BSDContinuationBound.modularidade_of_refined f.bsdO7
  bsdB6 := f.bsdB6
  bsdO6 := f.bsdO6
  bsdO7 := f.bsdO7
  hodgeB5 := f.hodgeB5
  hodgeO5 := f.hodgeO5
  ymB7 := f.ymB7
  ymO8 := f.ymO8

/-- As 11 folhas implicam o alvo real (`closedMath_real`). -/
theorem alvo_de_folhas {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (f : FolhasAbertas H Y) :
    ATK.ClosedMathReal.ClosedMathRealAlvo H Y :=
  ATK.ClosedMathReal.closedMath_real (lacunas_de_folhas f)

/-- E as 14 lacunas devolvem as 11 folhas: a redução não perde nem acrescenta nada. -/
theorem folhas_de_lacunas {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (l : ATK.ClosedMathReal.Lacunas H Y) :
    FolhasAbertas H Y :=
  ⟨l.rh, l.beal, l.nsO3, l.pnp, l.bsdB6, l.bsdO6, l.bsdO7, l.hodgeB5, l.hodgeO5, l.ymB7, l.ymO8⟩

/-- **Testemunha final**: o `FINAL_ROOT` real é habitado exatamente quando os quatro metadados e as
11 folhas valem. -/
theorem final_root_iff_folhas (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) (c f pr e : Prop) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) ↔
      c ∧ f ∧ pr ∧ e ∧ FolhasAbertas H Y := by
  rw [ATK.FinalRootSpec.final_root_real_nonempty_iff]
  exact ⟨fun ⟨a, b, c', d, l⟩ => ⟨a, b, c', d, folhas_de_lacunas l⟩,
    fun ⟨a, b, c', d, l⟩ => ⟨a, b, c', d, lacunas_de_folhas l⟩⟩

end ATK.Oraculo

#print axioms ATK.Oraculo.lacunas_de_folhas
#print axioms ATK.Oraculo.alvo_de_folhas
#print axioms ATK.Oraculo.folhas_de_lacunas
#print axioms ATK.Oraculo.final_root_iff_folhas

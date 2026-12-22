import ATK.FinalRootDirectV2

/-!
# Raiz com as hipóteses explícitas (sem `axiom`)

Versão anterior postulava três `axiom`s (`H`, `Y` e a existência da raiz `rootExistence`), o que
viola a regra do kernel (nenhum axioma além de `propext`, `Classical.choice`, `Quot.sound`) e faria
qualquer teorema que dependesse dela valer sem prova. Aqui os mesmos objetos entram como
**hipóteses**: os modelos `H`, `Y` e a existência da raiz são argumentos. Nada é afirmado.
-/

namespace ATK.AxiomaticRoot
open ATK.FinalRootDirectV2

/-- A raiz verificada relativa aos modelos `H`, `Y`. -/
def Verified (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) (_ : Unit) : Prop := Closed H Y

/-- A testemunha, como função da hipótese de existência (antes um `axiom`). -/
noncomputable def witness (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) (h : ∃ i : Unit, Verified H Y i) :
    { i : Unit // Verified H Y i } :=
  ⟨Classical.choose h, Classical.choose_spec h⟩

#print axioms witness
end ATK.AxiomaticRoot

import ATK.LCDU.Pointwise
import ATK.LCDUTerminalComposition
open ATK.LCDU
example : excess 2 5 1 2 = 2 := by norm_num [excess]
example : excess 2 0 1 2 = 0 := by norm_num [excess]
example : excess 2 5 1 0 = 0 := by norm_num [excess]
example (h : ATK.GeneratingLaws.LCDU) :
    ATK.Conditional.NavierStokes.ClayStatementA ATK.LigacaoNS.modeloNS :=
  ATK.LCDUTerminalComposition.clay_of_lcdu h
#print axioms ATK.LCDUTerminalComposition.clay_of_lcdu

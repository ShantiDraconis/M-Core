import ATK.ClosedMathReal
import ATK.MordellWeilGeral

set_option warningAsError true

theorem t01 : ATK.LigacaoBSD.MordellWeil :=
  ATK.MordellWeilGeral.mordellWeil

#print axioms t01
#print axioms ATK.MordellWeilGeral.mordellWeil

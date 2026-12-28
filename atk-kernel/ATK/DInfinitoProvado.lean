import ATK.ZeroClasses.LittlewoodMu
import ATK.DInfinito

/-!
Separado de `ATK.DInfinito` (commit 44be1b50) para desfazer o ciclo de imports
DInfinito → LittlewoodMu → … → ZetaTroca → DInfinito; o nome do teorema não muda.
-/

open Filter Topology
open ATK.Conditional.Riemann ATK.ForaDaLinha ATK.FechamentoO1 ATK.BaezDuarteBridge

namespace ATK.DInfinito

-- `rh_iff_dInf_eq_zero_proved` (mesmo enunciado, mesma prova) já é declarado em
-- `ATK.ZeroClasses.LittlewoodMu`; redeclará-lo aqui quebrava o build de `ATKExtra`.
example : RiemannHypothesis ↔ dInf = 0 := rh_iff_dInf_eq_zero_proved

end ATK.DInfinito

#print axioms ATK.DInfinito.rh_iff_dInf_eq_zero_proved

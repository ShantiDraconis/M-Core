import ATK.ZeroClasses.LittlewoodMu
import ATK.DInfinito

/-!
Separado de `ATK.DInfinito` (commit 44be1b50) para desfazer o ciclo de imports
DInfinito → LittlewoodMu → … → ZetaTroca → DInfinito; o nome do teorema não muda.
-/

open Filter Topology
open ATK.Conditional.Riemann ATK.ForaDaLinha ATK.FechamentoO1 ATK.BaezDuarteBridge

namespace ATK.DInfinito

/-- Exact infimum equivalence using the existing necessity producer. -/
theorem rh_iff_dInf_eq_zero_proved : RiemannHypothesis ↔ dInf = 0 :=
  rh_iff_dInf_eq_zero ATK.ZeroClasses.LittlewoodMu.necessidadeRH

end ATK.DInfinito

#print axioms ATK.DInfinito.rh_iff_dInf_eq_zero_proved

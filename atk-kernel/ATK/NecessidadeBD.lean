import ATK.NecessidadeBDBase
import ATK.ZeroClasses.LittlewoodMu

/-! O produtor clássico fornece as entradas sob RH. O lema genérico permanece em
NecessidadeBDBase, independente do produtor. Nenhuma afirmação de RH incondicional. -/

open Filter Topology
open ATK.Conditional.Riemann ATK.BaezDuarteBridge

namespace ATK.NecessidadeBD

/-- Necessidade de Báez-Duarte: o parâmetro demonstrativo foi preenchido. -/
theorem necessidade_de_entradas :
    RiemannHypothesis → Tendsto DN atTop (𝓝 0) :=
  necessidade_de_entradas_of ATK.ZeroClasses.LittlewoodMu.entradas

/-- Critério de Báez-Duarte, sem parâmetro externo. -/
theorem rh_iff_DN_of_entradas :
    RiemannHypothesis ↔ Tendsto DN atTop (𝓝 0) :=
  rh_iff_DN_of_entradas_of ATK.ZeroClasses.LittlewoodMu.entradas

end ATK.NecessidadeBD

#print axioms ATK.NecessidadeBD.necessidade_de_entradas
#print axioms ATK.NecessidadeBD.rh_iff_DN_of_entradas

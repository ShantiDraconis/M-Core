import ATK.Conditional.Hodge
import ATK.Conditional.YangMills
import ATK.ModelFidelity

/-!
# As folhas de Hodge e de Yang–Mills sobre modelos abstratos (30/12/2026)

Em `ATK.Oraculo.FolhasAbertas H Y`, os campos `hodgeB5`, `hodgeO5`, `ymB7` e `ymO8` são enunciados
sobre um `HodgeModel` `H` e um `YMModel` `Y` arbitrários. Este arquivo mostra no kernel que cada um
desses quatro enunciados é independente dos axiomas do modelo abstrato: vale num modelo e falha em
outro. Logo nenhum deles pode ser provado para todo modelo; só pode fechar sobre um modelo concreto
e fiel (por exemplo `ATK.Oraculo.ModelosConcretos20261229`). Nada aqui prova nem refuta o problema
original; o arquivo só fixa em que forma as quatro folhas estão abertas.
-/

namespace ATK.FolhasModeloAbstrato

open ATK.Conditional.Hodge ATK.Conditional.YangMills

/-- Modelo de Hodge de dimensão `d` em que toda classe é de Hodge e nenhuma é algébrica. -/
def hodgeSemCiclos (d : ℕ) : HodgeModel.{0, 0} where
  Variety := Unit
  SmoothProjective := fun _ => True
  dim := fun _ => d
  Class := fun _ _ => Unit
  IsHodge := fun _ => True
  IsAlgebraic := fun _ => False

theorem knownCases_trivial : KnownCases ATK.ModelFidelity.trivialHodge :=
  fun _ _ _ _ _ _ => True.intro

theorem not_knownCases : ¬ KnownCases (hodgeSemCiclos 0) :=
  fun h => h () True.intro 0 () (Or.inl (Nat.zero_le 1)) True.intro

theorem middle_trivial : MiddleCodimensionQ ATK.ModelFidelity.trivialHodge :=
  (middleClassical_iff _).mpr fun _ _ _ _ _ _ _ => True.intro

theorem not_middle : ¬ MiddleCodimensionQ (hodgeSemCiclos 4) :=
  fun h => (middleClassical_iff _).mp h () True.intro 2 () le_rfl le_rfl True.intro

/-- Modelo de Yang–Mills em que os axiomas OS valem e a reconstrução não dá teoria de Yang–Mills. -/
def ymSemReconstrucao : YMModel.{0, 0, 0} where
  Group := Unit
  CompactSimple := fun _ => True
  Euclidean := Unit
  OSAxioms := fun _ _ => True
  ClusterRate := fun _ _ => True
  Quantum := Unit
  reconstruct := fun _ => ()
  IsQuantumYM := fun _ _ => False
  GapAtLeast := fun _ _ => False

/-- Modelo de Yang–Mills com grupo compacto simples e sem medida que satisfaça os axiomas OS. -/
def ymSemMedida : YMModel.{0, 0, 0} where
  Group := Unit
  CompactSimple := fun _ => True
  Euclidean := Unit
  OSAxioms := fun _ _ => False
  ClusterRate := fun _ _ => False
  Quantum := Unit
  reconstruct := fun _ => ()
  IsQuantumYM := fun _ _ => False
  GapAtLeast := fun _ _ => False

theorem os_trivial : OSReconstruction ATK.ModelFidelity.trivialYM :=
  fun _ _ _ => ⟨True.intro, fun _ _ => True.intro⟩

theorem not_os : ¬ OSReconstruction ymSemReconstrucao :=
  fun h => (h () () True.intro).1

theorem constructive_trivial : ConstructiveYM4DQ ATK.ModelFidelity.trivialYM :=
  (constructiveYM4D_iff_classical _).mpr fun _ _ => ⟨(), True.intro, 1, one_pos, True.intro⟩

theorem not_constructive : ¬ ConstructiveYM4DQ ymSemMedida := by
  intro h
  obtain ⟨_, hμ, _⟩ := (constructiveYM4D_iff_classical _).mp h () True.intro
  exact hμ

/-- As quatro folhas abstratas são independentes do modelo: cada uma vale num modelo e falha
em outro, de modo que nenhuma é teorema sobre todo modelo. -/
theorem hodgeB5_independente :
    (∃ H : HodgeModel.{0, 0}, KnownCases H) ∧ ¬ ∀ H : HodgeModel.{0, 0}, KnownCases H :=
  ⟨⟨_, knownCases_trivial⟩, fun h => not_knownCases (h _)⟩

theorem hodgeO5_independente :
    (∃ H : HodgeModel.{0, 0}, MiddleCodimensionQ H) ∧
      ¬ ∀ H : HodgeModel.{0, 0}, MiddleCodimensionQ H :=
  ⟨⟨_, middle_trivial⟩, fun h => not_middle (h _)⟩

theorem ymB7_independente :
    (∃ Y : YMModel.{0, 0, 0}, OSReconstruction Y) ∧ ¬ ∀ Y : YMModel.{0, 0, 0}, OSReconstruction Y :=
  ⟨⟨_, os_trivial⟩, fun h => not_os (h _)⟩

theorem ymO8_independente :
    (∃ Y : YMModel.{0, 0, 0}, ConstructiveYM4DQ Y) ∧ ¬ ∀ Y : YMModel.{0, 0, 0}, ConstructiveYM4DQ Y :=
  ⟨⟨_, constructive_trivial⟩, fun h => not_constructive (h _)⟩

end ATK.FolhasModeloAbstrato

#print axioms ATK.FolhasModeloAbstrato.hodgeB5_independente
#print axioms ATK.FolhasModeloAbstrato.hodgeO5_independente
#print axioms ATK.FolhasModeloAbstrato.ymB7_independente
#print axioms ATK.FolhasModeloAbstrato.ymO8_independente

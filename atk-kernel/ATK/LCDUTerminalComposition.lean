import ATK.GeneratingLaws.LCDU
import ATK.NSCriterio

namespace ATK.LCDUTerminalComposition

open ATK.LigacaoNS
open ATK.Conditional.NavierStokes

/-- The exact B3 bridge previously reproduced at the isolated execution pin. -/
theorem b3 : ATK.Termos.NS.ponteB3 modeloNS :=
  ATK.NSCriterio.criterio

/-- The original Clay proposition follows from the exact LCDU producer.
    LCDU is deliberately an explicit premise, not an asserted inhabitant. -/
theorem clay_of_lcdu (h : ATK.GeneratingLaws.LCDU) :
    ClayStatementA modeloNS :=
  ATK.Termos.NS.fecha b3 h

/-- Unfolded official statement, with unchanged admissibility and solution. -/
theorem clay_official_of_lcdu (h : ATK.GeneratingLaws.LCDU) :
    ∀ ν : ℝ, 0 < ν → ∀ u₀ : SchwartzMap E3 E3,
      (∀ x, div u₀ x = 0) → ∃ U P, SolucaoGlobal ν u₀ U P :=
  clayA_iff.mp (clay_of_lcdu h)

/-- Failure of the global statement excludes the LCDU producer. -/
theorem not_lcdu_of_not_clay (h : ¬ ClayStatementA modeloNS) :
    ¬ ATK.GeneratingLaws.LCDU :=
  fun hO3 => h (clay_of_lcdu hO3)

end ATK.LCDUTerminalComposition

#print axioms ATK.LCDUTerminalComposition.b3
#print axioms ATK.LCDUTerminalComposition.clay_of_lcdu
#print axioms ATK.LCDUTerminalComposition.clay_official_of_lcdu
#print axioms ATK.LCDUTerminalComposition.not_lcdu_of_not_clay

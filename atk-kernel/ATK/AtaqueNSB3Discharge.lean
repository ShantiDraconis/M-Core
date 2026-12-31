import ATK.AtaqueNS
import ATK.NSCriterio

namespace ATK.AtaqueNS
open ATK.Conditional.NavierStokes ATK.LigacaoNS

/-- Reuse the actual criterion rather than receiving B3 as a premise.
    The explosion premise remains necessary in this implication. -/
theorem explosao_enstrofia_proved (h : Explosao) :
    ∃ d, modeloNS.Admissible d ∧ ∃ T : ℝ, 0 < T ∧ modeloNS.SmoothOn d T ∧
      ∀ B : ℝ, ∃ t ∈ Set.Ico 0 T, B < modeloNS.enstrophy d t :=
  explosao_enstrofia ATK.NSCriterio.criterio h

theorem regularidade_de_cota_proved
    (hA : EnstrophyAPrioriBoundQ modeloNS) : ¬ Explosao :=
  regularidade_de_cota ATK.NSCriterio.criterio ((ATK.Conditional.NavierStokes.EnstrophyAPrioriBound_iff_real _).mp hA)

#print axioms explosao_enstrofia_proved
#print axioms regularidade_de_cota_proved
end ATK.AtaqueNS

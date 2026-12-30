import ATK.MordellWeilGeral
import ATK.BSDDirichletBound
import ATK.LigacaoBSDTestes
import ATK.BSDRefinada

/-! Initial convergence removes the separate finite-central-order requirement.
Entire continuation is still a hypothesis; no rank or refined BSD equality is asserted. -/
namespace ATK.BSDContinuationBound

open ATK.LigacaoBSD

theorem finite_order_of_continuation {E : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hF : Continuacao E F) : analyticOrderAt F 1 ≠ ⊤ :=
  ATK.LigacaoBSDTestes.ordem_ne_top (ATK.BSDDirichletBound.lSeries_summable_four E) hF

theorem modularidade_iff_continuation :
    Modularidade ↔
      ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ F, Continuacao E F := by
  constructor
  · intro h E hE
    obtain ⟨F, hF, _⟩ := h E hE
    exact ⟨F, hF⟩
  · intro h E hE
    obtain ⟨F, hF⟩ := h E hE
    exact ⟨F, hF, finite_order_of_continuation hF⟩

/-- O7 supplies the entire continuation; the auxiliary convergence handles finite order. -/
theorem modularidade_of_refined
    (hO7 : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto) :
    Modularidade := by
  apply modularidade_iff_continuation.mpr
  intro E hE
  obtain ⟨_, Lc, _⟩ := ATK.BSDRefinada.refinedOpen_iff.mp hO7 E hE
  exact ⟨Lc.L, Lc.continuacao⟩

/-- Conditional composition, with no separate modularity input. -/
theorem full_of_remaining (hMW : MordellWeil)
    (hB6 : ATK.Conditional.BSD.GrossZagierKolyvagin ATK.BSDRefinada.modeloCompleto)
    (hO6 : ATK.Conditional.BSD.RankOpenQ ATK.BSDRefinada.modeloCompleto)
    (hO7 : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto) :
    ATK.BSDRefinada.ClayBSDCompleto :=
  (ATK.BSDRefinada.bsdFull_iff (modularidade_of_refined hO7) hMW).mp
    (ATK.Conditional.BSD.bsd_conditional hB6 hO6 hO7)

/-- Composition with the exact Mordell–Weil producer supplied. -/
theorem full_of_remaining_proved
    (hB6 : ATK.Conditional.BSD.GrossZagierKolyvagin ATK.BSDRefinada.modeloCompleto)
    (hO6 : ATK.Conditional.BSD.RankOpenQ ATK.BSDRefinada.modeloCompleto)
    (hO7 : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto) :
    ATK.BSDRefinada.ClayBSDCompleto :=
  full_of_remaining ATK.MordellWeilGeral.mordellWeil hB6 hO6 hO7

end ATK.BSDContinuationBound

#print axioms ATK.BSDContinuationBound.finite_order_of_continuation
#print axioms ATK.BSDContinuationBound.modularidade_iff_continuation
#print axioms ATK.BSDContinuationBound.modularidade_of_refined
#print axioms ATK.BSDContinuationBound.full_of_remaining

#print axioms ATK.BSDContinuationBound.full_of_remaining_proved

import ATK.PonteModularCurva32
import ATK.BSDE32RefinedFrontier
import ATK.BSDSharpConvergence

namespace ATK.BSDE32ExactConsumers

open ATK.L4Base ATK.BSDInvariantes ATK.BSDRefinada ATK.PonteModularCurva32

/-- Exact consumer of row 966; no global ClayBSD premise. -/
theorem clay_E32_unconditional (Lc : LFunctionContinued E32) : Lc.L 1 ≠ 0 := by
  obtain ⟨Lc', hLc'⟩ := bsd_E32_iff.mp bsdConjecture_E32
  rw [Subsingleton.elim Lc Lc']
  exact hLc'

theorem clay_curva32_unconditional {F : ℂ → ℂ}
    (hF : ATK.LigacaoBSD.Continuacao E32 F) : F 1 ≠ 0 :=
  clay_E32_unconditional (LFunctionContinued.ofContinuacao hF)

theorem refined_E32_central_value_iff :
    FormulaRefinada E32 ↔ Finite (sha E32) ∧
      Lcurva32 1 = ((periodo E32 * Nat.card (sha E32) / 8 : ℝ) : ℂ) := by
  let Lc : LFunctionContinued E32 := LFunctionContinued.ofContinuacao existe_continuacao
  have h := formula_E32_iff_of_ne_zero Lc (clay_E32_unconditional Lc)
  rw [ATK.BSDE32CompletionBridge.tamagawa_E32] at h
  push_cast at h
  push_cast
  ring_nf at h ⊢
  simpa [Lc, LFunctionContinued.ofContinuacao] using h

end ATK.BSDE32ExactConsumers

#print axioms ATK.BSDE32ExactConsumers.clay_E32_unconditional
#print axioms ATK.BSDE32ExactConsumers.clay_curva32_unconditional
#print axioms ATK.BSDE32ExactConsumers.refined_E32_central_value_iff

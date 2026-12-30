import ATK.FinalRootSystem
import ATK.BSDUniversalCoefficientBound
import ATK.MordellWeilGeral
import ATK.NSCriterio

namespace ATK.FinalRootSystemWitness

/-- A typed bundle of the four recovered results, not a claim of account-wide completeness. -/
structure RecoveredWitness : Prop where
  composer : ATK.FinalRootSystem.Specification
  coefficientTransport : ∀ (f : ArithmeticFunction ℤ), f.IsMultiplicative →
    (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
      |f (p ^ k)| ≤ (p : ℤ) ^ (2 * k)) →
    ∀ n : ℕ, |f n| ≤ (n : ℤ) ^ 2
  nsBridge : ATK.Conditional.NavierStokes.EnstrophyBlowupCriterionQ ATK.LigacaoNS.modeloNS
  mordellWeil : ATK.LigacaoBSD.MordellWeil

theorem recovered_witness : RecoveredWitness :=
  ⟨ATK.FinalRootSystem.composition_sound,
   ATK.BSDUniversalCoefficientBound.global_bound,
   ATK.NSCriterio.criterio,
   ATK.MordellWeilGeral.mordellWeil⟩

#print axioms recovered_witness
end ATK.FinalRootSystemWitness

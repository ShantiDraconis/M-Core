import ATK.WilsonConditionalMeasurability20261231
import Mathlib.Probability.Kernel.Defs

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ATK.BaseRedeCalibre
variable {d L : ℕ} [NeZero L] {G : Type*}
 [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-- The original finite Wilson lattice one-site conditional law, now
an actual Mathlib probability kernel indexed by exterior assignments. -/
noncomputable def wilsonSiteKernel (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (μ : Measure G) [IsProbabilityMeasure μ] (s : Sitio d L) (β : ℝ) :
    Kernel (ExteriorIndex s → G) (Fin d → G) where
  toFun z := siteLaw χ (exteriorRepresentative s z) s β (Measure.pi fun _ : Fin d => μ)
  measurable' := Measure.measurable_of_measurable_coe _ (fun A hA =>
    exteriorSiteLaw_measurable χ hχ K hK0 hK μ s β A hA)

theorem wilsonSiteKernel_markov (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (μ : Measure G) [IsProbabilityMeasure μ] (s : Sitio d L) (β : ℝ) :
    IsMarkovKernel (wilsonSiteKernel χ hχ K hK0 hK μ s β) :=
  ⟨fun z => siteLaw_probability χ hχ K hK0 hK (exteriorRepresentative s z) s β _⟩

/-- Consumer of the typed Markov kernel on original global Wilson events:
this is precisely the disintegration identity rather than a standalone
model satisfying a formal interface. -/
theorem wilsonSiteKernel_replay (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (μ : Measure G) [IsProbabilityMeasure μ] (s : Sitio d L) (β : ℝ)
    (A : Set (Fin d → G)) (B : Set (ExteriorIndex s → G))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ATK.BoundedWilsonLaw.normalizedWilson χ μ d L β (siteSplit s ⁻¹' (A ×ˢ B)) =
      (ATK.BoundedWilsonLaw.partition χ μ d L β)⁻¹ *
        (∫⁻ z in B, ENNReal.ofReal
          (sitePartition χ (exteriorRepresentative s z) s β
             (Measure.pi fun _ : Fin d => μ)) *
          wilsonSiteKernel χ hχ K hK0 hK μ s β z A
          ∂(Measure.pi fun _ : ExteriorIndex s => μ)) :=
  normalizedWilson_site_rectangle χ hχ K hK0 hK μ s β A B hA hB

#print axioms wilsonSiteKernel
#print axioms wilsonSiteKernel_markov
#print axioms wilsonSiteKernel_replay
end ATK.BaseRedeCalibre

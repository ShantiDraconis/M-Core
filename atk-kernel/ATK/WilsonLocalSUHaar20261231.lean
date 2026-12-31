import ATK.WilsonLocalHaarKernel20261231
import ATK.SpecialUnitaryWilsonProducer

open MeasureTheory
open scoped ENNReal
open ATK.BaseWilsonMedida ATK.BaseRedeCalibre ATK.SpecialUnitaryWilsonProducer
namespace ATK.SpecialUnitaryWilsonProducer
variable {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance suLocalMS : MeasurableSpace (SU N) := borel _
local instance suLocalBorel : BorelSpace (SU N) := ⟨rfl⟩
local instance suLocalInv : ContinuousInv (SU N) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val
local instance matrixLocalSecondCountable : SecondCountableTopology (Matrix N N ℂ) :=
  inferInstanceAs (SecondCountableTopology (N → N → ℂ))
local instance suLocalSecondCountable : SecondCountableTopology (SU N) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance suLocalT2 : T2Space (SU N) := Topology.IsEmbedding.subtypeVal.t2Space
local instance suLocalTopGroup : IsTopologicalGroup (SU N) where

variable {d L : ℕ} [NeZero L]
/-- Genuine product Haar probability on outgoing links at one site. -/
noncomputable def suSiteHaar (d : ℕ) : Measure (Fin d → SU N) :=
  Measure.pi (fun _ : Fin d => suHaar (N := N))

theorem suSiteHaar_probability : IsProbabilityMeasure (suSiteHaar (N := N) d) := by
  letI := suHaar_probability (N := N)
  unfold suSiteHaar
  infer_instance

/-- The actual local finite-volume SU(N) Gibbs law is a probability measure
with the exact normalization, for all exterior assignments and lattice sizes. -/
theorem suSiteLaw_probability (U : Elos d L (SU N)) (s : Sitio d L) (β : ℝ) :
    IsProbabilityMeasure (siteLaw suTrace U s β (suSiteHaar (N := N) d)) := by
  letI := suSiteHaar_probability (N := N) (d := d)
  exact siteLaw_probability suTrace suTrace_measurable (Fintype.card N) (by positivity)
    suTrace_abs U s β _

theorem suSiteDensity_integral_one (U : Elos d L (SU N)) (s : Sitio d L) (β : ℝ) :
    ∫ g, siteDensity suTrace U s β (suSiteHaar (N := N) d) g
       ∂(suSiteHaar (N := N) d) = 1 := by
  letI := suSiteHaar_probability (N := N) (d := d)
  exact siteDensity_integral_one suTrace suTrace_measurable (Fintype.card N) (by positivity)
    suTrace_abs U s β _

theorem suSiteDensity_deviation (U : Elos d L (SU N)) (s : Sitio d L)
    (β : ℝ) (g : Fin d → SU N) :
    |siteDensity suTrace U s β (suSiteHaar (N := N) d) g-1| ≤
      Real.exp (|β| * (6*(Fintype.card N : ℝ)*(d:ℝ)^2))-1 := by
  letI := suSiteHaar_probability (N := N) (d := d)
  exact siteDensity_deviation suTrace suTrace_measurable (Fintype.card N) (by positivity)
    suTrace_abs U s β _ g


theorem suSiteLaw_event_comparison (U : Elos d L (SU N)) (s : Sitio d L)
    (β : ℝ) (A : Set (Fin d → SU N)) (hA : MeasurableSet A) :
    let D := |β| * (6*(Fintype.card N : ℝ)*(d:ℝ)^2)
    ENNReal.ofReal (Real.exp (-D))*suSiteHaar (N := N) d A ≤
       siteLaw suTrace U s β (suSiteHaar (N := N) d) A ∧
    siteLaw suTrace U s β (suSiteHaar (N := N) d) A ≤
       ENNReal.ofReal (Real.exp D)*suSiteHaar (N := N) d A := by
  letI := suSiteHaar_probability (N := N) (d := d)
  exact siteLaw_event_comparison suTrace suTrace_measurable (Fintype.card N)
    (by positivity) suTrace_abs U s β _ A hA

open Filter Topology

/-- Exact local strong-coupling obstruction: no matter how the finite lattice
sizes or exterior configurations vary, normalized one-site densities tend to
Haar when the coupling tends to zero. This is not a continuum faithfulness
statement or a bound on the true Yang–Mills spectral gap. -/
theorem suSiteDensity_tendsTo_haar (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (U : ∀ n, Elos d (L n) (SU N)) (s : ∀ n, Sitio d (L n))
    (β : ℕ → ℝ) (hβ : Tendsto β atTop (𝓝 0))
    (g : ℕ → (Fin d → SU N)) :
    Tendsto (fun n => siteDensity suTrace (U n) (s n) (β n)
       (suSiteHaar (N := N) d) (g n)) atTop (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  have hD : Tendsto (fun n => |β n| * (6*(Fintype.card N : ℝ)*(d:ℝ)^2))
      atTop (𝓝 0) := by
    simpa using (hβ.abs.mul_const (6*(Fintype.card N : ℝ)*(d:ℝ)^2))
  have hE : Tendsto (fun n => Real.exp (|β n| * (6*(Fintype.card N : ℝ)*(d:ℝ)^2))-1)
      atTop (𝓝 0) := by
    simpa using ((Real.continuous_exp.continuousAt.tendsto.comp hD).sub_const 1)
  apply squeeze_zero (fun n => abs_nonneg _) _ hE
  intro n
  exact suSiteDensity_deviation (U n) (s n) (β n) (g n)

#print axioms suSiteLaw_event_comparison
#print axioms suSiteHaar_probability
#print axioms suSiteLaw_probability
#print axioms suSiteDensity_integral_one
#print axioms suSiteDensity_deviation
#print axioms suSiteDensity_tendsTo_haar
end ATK.SpecialUnitaryWilsonProducer

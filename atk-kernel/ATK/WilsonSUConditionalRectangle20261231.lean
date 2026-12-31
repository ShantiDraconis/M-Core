import ATK.WilsonConditionalMeasurability20261231
import ATK.WilsonLocalSUHaar20261231

open MeasureTheory
open scoped ENNReal
open ATK.BaseWilsonMedida ATK.BaseRedeCalibre ATK.SpecialUnitaryWilsonProducer
namespace ATK.SpecialUnitaryWilsonProducer
variable {N : Type*} [Fintype N] [DecidableEq N]
attribute [local instance] suLocalMS suLocalBorel suLocalInv
  matrixLocalSecondCountable suLocalSecondCountable suLocalT2 suLocalTopGroup

variable {d L : ℕ} [NeZero L]
/-- The original SU(N) Wilson probability admits the exact local-site
conditional kernel on every pair of measurable local and exterior events.
The exterior marginal is weighted by the true local partition. -/
theorem actual_suWilson_site_rectangle (s : Sitio d L) (β : ℝ)
    (A : Set (Fin d → SU N)) (B : Set (ExteriorIndex s → SU N))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    suWilson (N := N) d L β (siteSplit s ⁻¹' (A ×ˢ B)) =
      (ATK.BoundedWilsonLaw.partition (suTrace (N:=N)) (suHaar (N:=N)) d L β)⁻¹ *
        (∫⁻ z in B, ENNReal.ofReal
          (sitePartition suTrace (exteriorRepresentative s z) s β (suSiteHaar (N := N) d)) *
          siteLaw suTrace (exteriorRepresentative s z) s β (suSiteHaar (N := N) d) A
          ∂(Measure.pi fun _ : ExteriorIndex s => suHaar (N := N))) := by
  letI := suHaar_probability (N := N)
  exact normalizedWilson_site_rectangle suTrace suTrace_measurable
    (Fintype.card N) (by positivity) suTrace_abs suHaar s β A B hA hB

theorem actual_suWilson_exterior_marginal (s : Sitio d L) (β : ℝ)
    (B : Set (ExteriorIndex s → SU N)) (hB : MeasurableSet B) :
    suWilson (N := N) d L β (siteSplit s ⁻¹' (Set.univ ×ˢ B)) =
      (ATK.BoundedWilsonLaw.partition (suTrace (N:=N)) (suHaar (N:=N)) d L β)⁻¹ *
        (∫⁻ z in B, ENNReal.ofReal
          (sitePartition suTrace (exteriorRepresentative s z) s β (suSiteHaar (N := N) d))
          ∂(Measure.pi fun _ : ExteriorIndex s => suHaar (N := N))) := by
  rw [actual_suWilson_site_rectangle s β Set.univ B MeasurableSet.univ hB]
  apply congrArg (fun x => (ATK.BoundedWilsonLaw.partition (suTrace (N:=N)) (suHaar (N:=N)) d L β)⁻¹*x)
  apply lintegral_congr
  intro z
  letI := suSiteLaw_probability (exteriorRepresentative s z) s β
  rw [measure_univ,mul_one]

/-- Volume-independent relative local event envelope under the global
original Wilson law, including arbitrary exterior restrictions. -/
theorem actual_suWilson_rectangle_comparison (s : Sitio d L) (β : ℝ)
    (A : Set (Fin d → SU N)) (B : Set (ExteriorIndex s → SU N))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let D := |β| * (6*(Fintype.card N : ℝ)*(d:ℝ)^2)
    ENNReal.ofReal (Real.exp (-D))*suSiteHaar (N := N) d A *
      suWilson (N := N) d L β (siteSplit s ⁻¹' (Set.univ ×ˢ B)) ≤
      suWilson (N := N) d L β (siteSplit s ⁻¹' (A ×ˢ B)) ∧
    suWilson (N := N) d L β (siteSplit s ⁻¹' (A ×ˢ B)) ≤
      ENNReal.ofReal (Real.exp D)*suSiteHaar (N := N) d A *
      suWilson (N := N) d L β (siteSplit s ⁻¹' (Set.univ ×ˢ B)) := by
  let D := |β| * (6*(Fintype.card N : ℝ)*(d:ℝ)^2)
  let μl := suSiteHaar (N := N) d
  let μe := Measure.pi (fun _ : ExteriorIndex s => suHaar (N := N))
  let Z := fun z => ENNReal.ofReal
    (sitePartition suTrace (exteriorRepresentative s z) s β μl)
  let P := fun z => siteLaw suTrace (exteriorRepresentative s z) s β μl A
  let M := (ATK.BoundedWilsonLaw.partition (suTrace (N:=N)) (suHaar (N:=N)) d L β)⁻¹
  let lo := ENNReal.ofReal (Real.exp (-D))*μl A
  let hi := ENNReal.ofReal (Real.exp D)*μl A
  change lo*suWilson (N := N) d L β (siteSplit s ⁻¹' (Set.univ ×ˢ B)) ≤ _ ∧
    _ ≤ hi*suWilson (N := N) d L β (siteSplit s ⁻¹' (Set.univ ×ˢ B))
  rw [actual_suWilson_site_rectangle s β A B hA hB, actual_suWilson_exterior_marginal s β B hB]
  change lo*(M*(∫⁻ z in B, Z z ∂μe)) ≤ M*(∫⁻ z in B,Z z*P z ∂μe) ∧
    M*(∫⁻ z in B,Z z*P z ∂μe) ≤ hi*(M*(∫⁻ z in B,Z z ∂μe))
  have hbounds (z : ExteriorIndex s → SU N) : lo ≤ P z ∧ P z ≤ hi :=
    suSiteLaw_event_comparison (exteriorRepresentative s z) s β A hA
  have hZ : Measurable Z := by
    letI := suHaar_probability (N := N)
    exact exteriorPartition_measurable suTrace suTrace_measurable (Fintype.card N)
      (by positivity) suTrace_abs suHaar s β
  have hl (z : ExteriorIndex s → SU N) : lo*Z z ≤ Z z*P z := by
    rw [mul_comm lo]
    exact mul_le_mul_right (hbounds z).1 (Z z)
  have hh (z : ExteriorIndex s → SU N) : Z z*P z ≤ hi*Z z := by
    rw [mul_comm hi]
    exact mul_le_mul_right (hbounds z).2 (Z z)
  constructor
  · rw [← mul_assoc, mul_comm lo M, mul_assoc, ← lintegral_const_mul lo hZ]
    exact mul_le_mul_right (lintegral_mono (μ := μe.restrict B) hl) M
  · rw [← mul_assoc, mul_comm hi M, mul_assoc, ← lintegral_const_mul hi hZ]
    exact mul_le_mul_right (lintegral_mono (μ := μe.restrict B) hh) M

#print axioms actual_suWilson_site_rectangle
#print axioms actual_suWilson_exterior_marginal
#print axioms actual_suWilson_rectangle_comparison
end ATK.SpecialUnitaryWilsonProducer

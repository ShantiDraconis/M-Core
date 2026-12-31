import ATK.WilsonConditionalLocality20261231
import ATK.WilsonConditionalInfluence20261231

open MeasureTheory
open ATK.BaseWilsonMedida ATK.BaseRedeCalibre ATK.SpecialUnitaryWilsonProducer
namespace ATK.SpecialUnitaryWilsonProducer
variable {N : Type*} [Fintype N] [DecidableEq N]
attribute [local instance] suLocalMS suLocalBorel suLocalInv
  matrixLocalSecondCountable suLocalSecondCountable suLocalT2 suLocalTopGroup
variable {d L : ℕ} [NeZero L]

/-- Exact vanishing of the finite Wilson conditional influence of any
remote change outside the actual plaquette neighborhood. -/
theorem actual_suWilson_conditional_locality
    (U V : Elos d L (SU N)) (s : Sitio d L) (β : ℝ)
    (hUV : ∀ y ∈ siteNeighborhood s, y ≠ s → ∀ k, U y k = V y k) :
    siteLaw suTrace U s β (suSiteHaar (N:=N) d) =
      siteLaw suTrace V s β (suSiteHaar (N:=N) d) := by
  exact wilson_siteLaw_locality suTrace U V s β _ hUV

/-- Actual SU(N) conditional event influence, uniformly in lattice
volume. The upper bound is strictly smaller than one for finite β;
it degenerates at large coupling and is not a physical spectral gap. -/
theorem actual_suWilson_conditional_influence
    (U V : Elos d L (SU N)) (s : Sitio d L) (β : ℝ)
    (A : Set (Fin d → SU N)) (hA : MeasurableSet A) :
    |(siteLaw suTrace U s β (suSiteHaar (N:=N) d)).real A -
     (siteLaw suTrace V s β (suSiteHaar (N:=N) d)).real A| ≤
    1-Real.exp (-(|β| *(6*(Fintype.card N:ℝ)*(d:ℝ)^2))) := by
  letI := suSiteHaar_probability (N := N) (d := d)
  exact wilson_siteLaw_conditional_influence suTrace suTrace_measurable (Fintype.card N)
    (by positivity) suTrace_abs U V s β _ A hA

#print axioms actual_suWilson_conditional_locality
#print axioms actual_suWilson_conditional_influence
end ATK.SpecialUnitaryWilsonProducer

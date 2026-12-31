import ATK.WilsonSiteFactorization20261231

/-! Measurability of the actual local conditional laws as a function
of the exterior configuration. This is the missing kernel domain
property, in addition to normalization and rectangle disintegration. -/
open MeasureTheory
open scoped ENNReal
namespace ATK.BaseRedeCalibre
open ATK.BaseWilsonMedida ATK.WilsonMeasurableProducer
variable {d L : ℕ} [NeZero L] {G : Type*}
 [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem exteriorPartition_measurable (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (μ : Measure G) [IsProbabilityMeasure μ] (s : Sitio d L) (β : ℝ) :
    Measurable (fun z : ExteriorIndex s → G => ENNReal.ofReal
        (sitePartition χ (exteriorRepresentative s z) s β (Measure.pi fun _ : Fin d => μ))) := by
  let μl := Measure.pi (fun _ : Fin d => μ)
  let w : (Fin d → G) × (ExteriorIndex s → G) → ℝ≥0∞ :=
    fun q => pesoWilson χ β ((siteSplit s).symm q)
  have hw : Measurable w :=
    (measurable_pesoWilson hχ β).comp (siteSplit s).symm.measurable
  have he : (fun z : ExteriorIndex s → G => ENNReal.ofReal
      (sitePartition χ (exteriorRepresentative s z) s β μl)) =
      fun z => ∫⁻ g, w (g,z) ∂μl := by
    funext z
    have hf (g : Fin d → G) : w (g,z) =
        ENNReal.ofReal (siteWeight χ (exteriorRepresentative s z) s β g) := by
      unfold w pesoWilson siteWeight
      rw [siteJoin_eq_siteUpdate]
    simp_rw [hf]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (siteWeight_integrable χ hχ K hK0 hK _ s β μl)]
    · rfl
    · filter_upwards [] with g
      exact (Real.exp_pos _).le
  change Measurable _
  rw [he]
  exact hw.lintegral_prod_left'

theorem exteriorSiteLaw_measurable (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (μ : Measure G) [IsProbabilityMeasure μ] (s : Sitio d L) (β : ℝ)
    (A : Set (Fin d → G)) (hA : MeasurableSet A) :
    Measurable (fun z : ExteriorIndex s → G =>
        siteLaw χ (exteriorRepresentative s z) s β (Measure.pi fun _ : Fin d => μ) A) := by
  let μl := Measure.pi (fun _ : Fin d => μ)
  let w : (Fin d → G) × (ExteriorIndex s → G) → ℝ≥0∞ :=
    fun q => pesoWilson χ β ((siteSplit s).symm q)
  have hw : Measurable w :=
    (measurable_pesoWilson hχ β).comp (siteSplit s).symm.measurable
  have hZ := exteriorPartition_measurable χ hχ K hK0 hK μ s β
  have hy : Measurable (fun z : ExteriorIndex s → G => ∫⁻ g in A, w (g,z) ∂μl) :=
    hw.lintegral_prod_left' (μ := μl.restrict A)
  have he : (fun z : ExteriorIndex s → G => siteLaw χ (exteriorRepresentative s z) s β μl A) =
      fun z => (ENNReal.ofReal (sitePartition χ (exteriorRepresentative s z) s β μl))⁻¹ *
        (∫⁻ g in A, w (g,z) ∂μl) := by
    funext z
    let U := exteriorRepresentative s z
    let Z := sitePartition χ U s β μl
    have hZpos : 0 < Z := sitePartition_pos χ hχ K hK0 hK U s β μl
    have hf (g : Fin d → G) : w (g,z) = ENNReal.ofReal (siteWeight χ U s β g) := by
      unfold w pesoWilson siteWeight U
      rw [siteJoin_eq_siteUpdate]
    rw [siteLaw,withDensity_apply _ hA]
    have hm : Measurable (fun g => w (g,z)) := hw.comp measurable_prodMk_right
    change (∫⁻ g in A, ENNReal.ofReal (siteDensity χ U s β μl g) ∂μl) =
      (ENNReal.ofReal Z)⁻¹*(∫⁻ g in A,w (g,z) ∂μl)
    rw [←lintegral_const_mul (μ := μl.restrict A) _ hm]
    apply lintegral_congr
    intro g
    rw [hf, ← ENNReal.ofReal_inv_of_pos hZpos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le)]
    congr 1
    unfold siteDensity
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact hZ.inv.mul hy

#print axioms exteriorPartition_measurable
#print axioms exteriorSiteLaw_measurable
end ATK.BaseRedeCalibre

import ATK.WilsonLocalHaarKernel20261231
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact partition of the original finite Wilson lattice into the links
based at a fixed site and its exterior. Product Haar reindexes without
changing the law; the original Boltzmann weight then factors by Tonelli. -/
open MeasureTheory
open scoped ENNReal
namespace ATK.BaseRedeCalibre
open ATK.BaseWilsonMedida ATK.WilsonMeasurableProducer
variable {d L : ℕ} [NeZero L] {G : Type*} [Group G] [MeasurableSpace G]

abbrev SiteIndex (s : Sitio d L) := {p : Sitio d L × Fin d // p.1 = s}
abbrev ExteriorIndex (s : Sitio d L) := {p : Sitio d L × Fin d // p.1 ≠ s}

def siteIndexEquiv (s : Sitio d L) : Fin d ≃ SiteIndex s where
  toFun j := ⟨(s,j), rfl⟩
  invFun p := p.1.2
  left_inv j := rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext p.2.symm rfl

noncomputable def siteSplit (s : Sitio d L) :
    ElosP d L G ≃ᵐ (Fin d → G) × (ExteriorIndex s → G) := by
  classical
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Sitio d L × Fin d => G)
    (fun p => p.1=s)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : SiteIndex s => G)
      (siteIndexEquiv s)).symm.prodCongr (MeasurableEquiv.refl _))

theorem siteSplit_measurePreserving (s : Sitio d L) (μ : Measure G)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (siteSplit (G := G) s)
      (Measure.pi (fun _ : Sitio d L × Fin d => μ))
      ((Measure.pi (fun _ : Fin d => μ)).prod
        (Measure.pi (fun _ : ExteriorIndex s => μ))) := by
  classical
  have h₁ := measurePreserving_piEquivPiSubtypeProd
    (α := fun _ : Sitio d L × Fin d => G) (fun _ => μ) (fun p => p.1=s)
  have h₂ := measurePreserving_piCongrLeft (α := fun _ : SiteIndex s => G)
    (fun _ => μ) (siteIndexEquiv s)
  have h₃ := (h₂.symm _).prod
    (MeasurePreserving.id (Measure.pi (fun _ : ExteriorIndex s => μ)))
  exact h₃.comp h₁

theorem siteSplit_local (s : Sitio d L) (V : ElosP d L G) (j : Fin d) :
    (siteSplit s V).1 j = V (s,j) := by
  rfl

theorem siteSplit_exterior (s : Sitio d L) (V : ElosP d L G)
    (p : ExteriorIndex s) : (siteSplit s V).2 p = V p.1 := by
  rfl

theorem siteJoin_local (s : Sitio d L) (g : Fin d → G)
    (z : ExteriorIndex s → G) (j : Fin d) :
    (siteSplit s).symm (g,z) (s,j) = g j := by
  rw [← siteSplit_local s ((siteSplit s).symm (g,z)) j,MeasurableEquiv.apply_symm_apply]

theorem siteJoin_exterior (s : Sitio d L) (g : Fin d → G)
    (z : ExteriorIndex s → G) (p : ExteriorIndex s) :
    (siteSplit s).symm (g,z) p.1 = z p := by
  rw [← siteSplit_exterior s ((siteSplit s).symm (g,z)) p,MeasurableEquiv.apply_symm_apply]

noncomputable def exteriorRepresentative (s : Sitio d L) (z : ExteriorIndex s → G) :
    Elos d L G := curry ((siteSplit s).symm ((fun _ => 1),z))

theorem siteJoin_eq_siteUpdate (s : Sitio d L) (g : Fin d → G)
    (z : ExteriorIndex s → G) :
    curry ((siteSplit s).symm (g,z)) = siteUpdate (exteriorRepresentative s z) s g := by
  classical
  funext x j
  by_cases hx : x=s
  · subst x
    simp only [curry,siteUpdate,if_pos rfl]
    exact siteJoin_local s g z j
  · simp only [curry,siteUpdate,if_neg hx,exteriorRepresentative]
    rw [siteJoin_exterior s g z ⟨(x,j),hx⟩,
      siteJoin_exterior s (fun _ => 1) z ⟨(x,j),hx⟩]

variable [MeasurableMul₂ G] [MeasurableInv G]

/-- Exact partition identity: the finite original lattice normalization
integrates its actual local real normalization over exterior Haar data. -/
theorem partition_eq_sitePartition_integral (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (μ : Measure G) [IsProbabilityMeasure μ] (s : Sitio d L) (β : ℝ) :
    ATK.BoundedWilsonLaw.partition χ μ d L β =
      ∫⁻ z : ExteriorIndex s → G, ENNReal.ofReal
        (sitePartition χ (exteriorRepresentative s z) s β
          (Measure.pi fun _ : Fin d => μ)) ∂(Measure.pi fun _ : ExteriorIndex s => μ) := by
  let μl := Measure.pi (fun _ : Fin d => μ)
  let μe := Measure.pi (fun _ : ExteriorIndex s => μ)
  let w : (Fin d → G) × (ExteriorIndex s → G) → ℝ≥0∞ :=
    fun q => pesoWilson χ β ((siteSplit s).symm q)
  have hw : Measurable w :=
    (measurable_pesoWilson hχ β).comp (siteSplit s).symm.measurable
  let hpres := siteSplit_measurePreserving s μ
  have hs := hpres.symm (siteSplit (G:=G) s)
  unfold ATK.BoundedWilsonLaw.partition
  calc
    _ = ∫⁻ q, w q ∂(μl.prod μe) := by
      symm
      exact hs.lintegral_comp (measurable_pesoWilson hχ β)
    _ = ∫⁻ z, ∫⁻ g, w (g,z) ∂μl ∂μe := lintegral_prod_symm' w hw
    _ = _ := by
      apply lintegral_congr
      intro z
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


/-- Exact disintegration of the original normalized Wilson measure on
local/exterior measurable rectangles. The exterior marginal includes its
true local partition function, not the unweighted Haar marginal. -/
theorem normalizedWilson_site_rectangle (χ : G → ℝ) (hχ : Measurable χ)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (μ : Measure G) [IsProbabilityMeasure μ] (s : Sitio d L) (β : ℝ)
    (A : Set (Fin d → G)) (B : Set (ExteriorIndex s → G))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ATK.BoundedWilsonLaw.normalizedWilson χ μ d L β
        (siteSplit s ⁻¹' (A ×ˢ B)) =
      (ATK.BoundedWilsonLaw.partition χ μ d L β)⁻¹ *
        (∫⁻ z in B, ENNReal.ofReal
          (sitePartition χ (exteriorRepresentative s z) s β
             (Measure.pi fun _ : Fin d => μ)) *
          siteLaw χ (exteriorRepresentative s z) s β
             (Measure.pi fun _ : Fin d => μ) A
          ∂(Measure.pi fun _ : ExteriorIndex s => μ)) := by
  let μl := Measure.pi (fun _ : Fin d => μ)
  let μe := Measure.pi (fun _ : ExteriorIndex s => μ)
  let w : (Fin d → G) × (ExteriorIndex s → G) → ℝ≥0∞ :=
    fun q => pesoWilson χ β ((siteSplit s).symm q)
  have hw : Measurable w :=
    (measurable_pesoWilson hχ β).comp (siteSplit s).symm.measurable
  have hAB := hA.prod hB
  rw [ATK.BoundedWilsonLaw.normalizedWilson, Measure.smul_apply,
      withDensity_apply _ ((siteSplit s).measurable hAB), smul_eq_mul]
  apply congrArg (fun x => (ATK.BoundedWilsonLaw.partition χ μ d L β)⁻¹*x)
  calc
    _ = ∫⁻ q in A×ˢB, w q ∂(μl.prod μe) := by
      have hh := (siteSplit_measurePreserving s μ).setLIntegral_comp_preimage hAB hw
      simpa only [w,MeasurableEquiv.symm_apply_apply] using hh
    _ = ∫⁻ z in B, ∫⁻ g in A, w (g,z) ∂μl ∂μe :=
      setLIntegral_prod_symm w hw.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      let U := exteriorRepresentative s z
      have hf (g : Fin d → G) : w (g,z) =
          ENNReal.ofReal (siteWeight χ U s β g) := by
        unfold w pesoWilson U siteWeight
        rw [siteJoin_eq_siteUpdate]
      have hZ : 0 < sitePartition χ U s β μl :=
        sitePartition_pos χ hχ K hK0 hK U s β μl
      change (∫⁻ g in A, w (g,z) ∂μl) =
        ENNReal.ofReal (sitePartition χ U s β μl) * siteLaw χ U s β μl A
      have hm : Measurable (fun g => ENNReal.ofReal (siteDensity χ U s β μl g)) :=
        ENNReal.measurable_ofReal.comp (siteDensity_measurable χ hχ U s β μl)
      rw [siteLaw,withDensity_apply _ hA]
      rw [← lintegral_const_mul (μ := μl.restrict A)
          (ENNReal.ofReal (sitePartition χ U s β μl)) hm]
      apply lintegral_congr
      intro g
      rw [hf,← ENNReal.ofReal_mul hZ.le]
      congr 1
      unfold siteDensity
      field_simp [hZ.ne']

#print axioms normalizedWilson_site_rectangle
#print axioms siteSplit_measurePreserving
#print axioms siteSplit_local
#print axioms siteSplit_exterior
#print axioms siteJoin_local
#print axioms siteJoin_exterior
#print axioms siteJoin_eq_siteUpdate
#print axioms partition_eq_sitePartition_integral
end ATK.BaseRedeCalibre

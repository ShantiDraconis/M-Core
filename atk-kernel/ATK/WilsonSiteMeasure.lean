import ATK.WilsonSiteProduct
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace ATK.WilsonSiteMeasure
open ATK.WilsonSiteProduct ATK.WilsonSiteCut ATK.WilsonSiteReflection
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory MeasureTheory.Measure
variable {d m : ℕ} [NeZero (2*m)] {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]

noncomputable local instance (τ : Fin d) : Fintype (B (m := m) τ) := Fintype.ofFinite _
noncomputable local instance (τ : Fin d) : Fintype (P (m := m) τ) := Fintype.ofFinite _

abbrev SumEdge (τ : Fin d) := B (m := m) τ ⊕ (P (m := m) τ ⊕ P (m := m) τ)

noncomputable def coordinateOrientation (τ : Fin d) (s : SumEdge (m := m) τ) : G ≃ᵐ G :=
  match s with
  | .inl _ => MeasurableEquiv.refl G
  | .inr (.inl _) => MeasurableEquiv.refl G
  | .inr (.inr p) =>
    if p.1.2 = τ then MeasurableEquiv.inv G else MeasurableEquiv.refl G

theorem coordinateOrientation_negative (τ : Fin d) (p : P (m := m) τ) (g : G) :
    coordinateOrientation τ (.inr (.inr p)) g = orient τ p g := by
  by_cases h : p.1.2 = τ <;> simp [coordinateOrientation, orient, h]

noncomputable def pack (τ : Fin d) :
    Configuration (m := m) τ G ≃ᵐ (SumEdge (m := m) τ → G) :=
  ((MeasurableEquiv.refl _).prodCongr
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : P (m := m) τ ⊕ P (m := m) τ => G)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : SumEdge (m := m) τ => G)).symm

noncomputable def assembleEquiv (τ : Fin d) :
    Configuration (m := m) τ G ≃ᵐ ElosP d (2*m) G :=
  (pack τ).trans ((MeasurableEquiv.piCongrRight (coordinateOrientation τ)).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Edge d m => G) (index τ)))

theorem assembleEquiv_apply (τ : Fin d) (z : Configuration (m := m) τ G) :
    assembleEquiv τ z = assemble τ z := by
  funext p
  obtain ⟨s,rfl⟩ := (index τ).surjective p
  change MeasurableEquiv.piCongrLeft (fun _ : Edge d m => G) (index τ)
      (MeasurableEquiv.piCongrRight (coordinateOrientation τ) (pack τ z)) ((index τ) s) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  change coordinateOrientation τ s (pack τ z s) = _
  rcases s with b | (p | p)
  · change z.1 b = assemble τ z b.1
    exact (assemble_boundary τ z b).symm
  · change z.2.1 p = assemble τ z p.1
    exact (assemble_positive τ z p).symm
  · change coordinateOrientation τ (.inr (.inr p)) (z.2.2 p) =
      assemble τ z (reflectEdge τ p.1)
    rw [coordinateOrientation_negative, assemble_negative]

variable (μ : Measure G) [IsProbabilityMeasure μ]

noncomputable def boundaryMeasure (τ : Fin d) : Measure (B (m := m) τ → G) :=
  Measure.pi fun _ => μ

noncomputable def halfMeasure (τ : Fin d) : Measure (P (m := m) τ → G) :=
  Measure.pi fun _ => μ

noncomputable def freeProduct (τ : Fin d) : Measure (Configuration (m := m) τ G) :=
  (boundaryMeasure μ τ).prod ((halfMeasure μ τ).prod (halfMeasure μ τ))

instance boundaryProbability (τ : Fin d) : IsProbabilityMeasure (boundaryMeasure (m := m) μ τ) := by
  unfold boundaryMeasure
  infer_instance

instance halfProbability (τ : Fin d) : IsProbabilityMeasure (halfMeasure (m := m) μ τ) := by
  unfold halfMeasure
  infer_instance

theorem coordinateOrientation_preserves [IsInvInvariant μ] (τ : Fin d)
    (s : SumEdge (m := m) τ) :
    MeasurePreserving (coordinateOrientation τ s) μ μ := by
  rcases s with b | (p | p)
  · exact MeasurePreserving.id μ
  · exact MeasurePreserving.id μ
  · by_cases h : p.1.2 = τ
    · simpa [coordinateOrientation, h, MeasurableEquiv.inv] using measurePreserving_inv μ
    · simp only [coordinateOrientation, if_neg h]; exact MeasurePreserving.id μ

theorem pack_preserves (τ : Fin d) :
    MeasurePreserving (pack (m := m) τ) (freeProduct μ τ) (Measure.pi fun _ : SumEdge (m := m) τ => μ) := by
  have h₁ := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : P (m := m) τ ⊕ P (m := m) τ => μ)
  have h₂ := (MeasurePreserving.id (boundaryMeasure (m := m) μ τ)).prod h₁
  have h₃ := measurePreserving_sumPiEquivProdPi_symm (fun _ : SumEdge (m := m) τ => μ)
  exact h₃.comp h₂

theorem assembleEquiv_preserves [IsInvInvariant μ] (τ : Fin d) :
    MeasurePreserving (assembleEquiv τ) (freeProduct μ τ)
      (Measure.pi fun _ : Edge d m => μ) := by
  have h₁ := measurePreserving_pi (fun _ : SumEdge (m := m) τ => μ)
    (fun _ : SumEdge (m := m) τ => μ) (coordinateOrientation_preserves μ τ)
  have h₂ := measurePreserving_piCongrLeft (fun _ : Edge d m => μ) (index τ)
  exact (h₂.comp h₁).comp (pack_preserves (m := m) μ τ)

theorem assemble_preserves [IsInvInvariant μ] (τ : Fin d) :
    MeasurePreserving (assemble τ) (freeProduct μ τ)
      (Measure.pi fun _ : Edge d m => μ) := by
  convert assembleEquiv_preserves μ τ using 1
  funext z
  exact (assembleEquiv_apply τ z).symm

section SU
variable {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance suMeasurable : MeasurableSpace (SU N) := borel _
local instance suBorel : BorelSpace (SU N) := ⟨rfl⟩
local instance suInv : ContinuousInv (SU N) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val
local instance matrixSecondCountable : SecondCountableTopology (Matrix N N ℂ) :=
  inferInstanceAs (SecondCountableTopology (N → N → ℂ))
local instance suSecondCountable : SecondCountableTopology (SU N) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance suT2 : T2Space (SU N) := Topology.IsEmbedding.subtypeVal.t2Space
local instance suTopGroup : IsTopologicalGroup (SU N) where

theorem suHaar_inversion : IsInvInvariant (suHaar (N := N)) := by
  letI := suHaar_probability (N := N)
  letI := suHaar_right (N := N)
  let ν := (suHaar (N := N)).inv
  have hν : ν Set.univ = 1 := by
    dsimp [ν]
    rw [Measure.inv_def, Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  letI : IsProbabilityMeasure ν := ⟨hν⟩
  letI : ν.IsMulLeftInvariant := by dsimp [ν]; infer_instance
  constructor
  exact ((haarMeasure_eq_iff (suHaarCompact (N := N)) ν).mpr hν).symm

theorem actual_su_assemble_preserves (τ : Fin d) :
    MeasurePreserving (assembleEquiv (G := SU N) τ) (freeProduct suHaar τ)
      (Measure.pi fun _ : Edge d m => suHaar) := by
  letI := suHaar_probability (N := N)
  letI := suHaar_inversion (N := N)
  exact assembleEquiv_preserves suHaar τ
end SU

#print axioms coordinateOrientation_negative
#print axioms assembleEquiv_apply
#print axioms coordinateOrientation_preserves
#print axioms pack_preserves
#print axioms assembleEquiv_preserves
#print axioms assemble_preserves
#print axioms suHaar_inversion
#print axioms actual_su_assemble_preserves
end ATK.WilsonSiteMeasure

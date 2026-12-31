import ATK.WilsonSUConditionalInfluence20261231

open MeasureTheory
namespace ATK.BaseRedeCalibre
variable {d L : ℕ} [NeZero L]

/-- Explicit local support in lattice coordinates, without assuming that
the points are distinct modulo the periodic lattice length. -/
noncomputable def neighborhoodEnvelope (s : Sitio d L) : Finset (Sitio d L) := by
  classical
  exact ({s} : Finset (Sitio d L)) ∪
    ((Finset.univ : Finset (Fin d)).image (fun i => s+e i)) ∪
    ((Finset.univ : Finset (Fin d)).image (fun i => s-e i)) ∪
    ((Finset.univ : Finset (Fin d × Fin d)).image (fun p => s-e p.1+e p.2))

theorem site_mem_neighborhoodEnvelope (s y : Sitio d L)
    (hy : y ∈ siteNeighborhood s) : y ∈ neighborhoodEnvelope s := by
  classical
  obtain ⟨x,i,j,hs,hy⟩ := hy
  change s=x ∨ s=x+e i ∨ s=x+e j at hs
  change y=x ∨ y=x+e i ∨ y=x+e j at hy
  unfold neighborhoodEnvelope
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  rcases hs with hs|hs|hs <;> rcases hy with hy|hy|hy
  · exact Or.inl (Or.inl (Or.inl (hy.trans hs.symm)))
  · exact Or.inl (Or.inl (Or.inr ⟨i,by rw [hs,hy]⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨j,by rw [hs,hy]⟩))
  · exact Or.inl (Or.inr ⟨i,by rw [hs,hy,add_sub_cancel_right]⟩)
  · exact Or.inl (Or.inl (Or.inl (hy.trans hs.symm)))
  · exact Or.inr ⟨(i,j),by simp [hs,hy]⟩
  · exact Or.inl (Or.inr ⟨j,by rw [hs,hy,add_sub_cancel_right]⟩)
  · exact Or.inr ⟨(j,i),by simp [hs,hy]⟩
  · exact Or.inl (Or.inl (Or.inl (hy.trans hs.symm)))

theorem neighborhoodEnvelope_card (s : Sitio d L) :
    (neighborhoodEnvelope s).card ≤ 1+d+d+d*d := by
  classical
  unfold neighborhoodEnvelope
  apply (Finset.card_union_le _ _).trans
  have hpos : ((Finset.univ : Finset (Fin d)).image (fun i => s+e i)).card ≤ d :=
    Finset.card_image_le.trans (by simp)
  have hneg : ((Finset.univ : Finset (Fin d)).image (fun i => s-e i)).card ≤ d :=
    Finset.card_image_le.trans (by simp)
  have hdiff : ((Finset.univ : Finset (Fin d × Fin d)).image
      (fun p => s-e p.1+e p.2)).card ≤ d*d :=
    Finset.card_image_le.trans (by simp)
  have h₁ := Finset.card_union_le ({s} : Finset (Sitio d L))
    ((Finset.univ : Finset (Fin d)).image (fun i => s+e i))
  have h₂ := Finset.card_union_le (({s} : Finset (Sitio d L)) ∪
    ((Finset.univ : Finset (Fin d)).image (fun i => s+e i)))
    ((Finset.univ : Finset (Fin d)).image (fun i => s-e i))
  simp only [Finset.card_singleton] at h₁
  omega

#print axioms site_mem_neighborhoodEnvelope
#print axioms neighborhoodEnvelope_card
end ATK.BaseRedeCalibre

open ATK.BaseWilsonMedida ATK.BaseRedeCalibre ATK.SpecialUnitaryWilsonProducer
namespace ATK.SpecialUnitaryWilsonProducer
variable {N : Type*} [Fintype N] [DecidableEq N]
attribute [local instance] suLocalMS suLocalBorel suLocalInv
  matrixLocalSecondCountable suLocalSecondCountable suLocalT2 suLocalTopGroup
variable {d L : ℕ} [NeZero L]

/-- Changing a single distant site's outgoing links has exactly zero
influence on the normalized conditional at s. -/
theorem actual_remote_site_update_zero_influence
    (U : Elos d L (SU N)) (s r : Sitio d L) (β : ℝ)
    (g : Fin d → SU N) (hr : r ∉ neighborhoodEnvelope s) :
    siteLaw suTrace (siteUpdate U r g) s β (suSiteHaar (N:=N) d) =
      siteLaw suTrace U s β (suSiteHaar (N:=N) d) := by
  apply actual_suWilson_conditional_locality
  intro y hy _ k
  have hne : y ≠ r := fun he => hr (he ▸ site_mem_neighborhoodEnvelope s y hy)
  simp [siteUpdate,hne]

/-- The total finite row of actual conditional influences has an explicit
volume-independent bound. Each summand may use a different perturbation
and a different local measurable event. -/
theorem actual_suWilson_influence_row
    (U : Elos d L (SU N)) (s : Sitio d L) (β : ℝ)
    (g : Sitio d L → Fin d → SU N) (A : Sitio d L → Set (Fin d → SU N))
    (hA : ∀ r, MeasurableSet (A r)) :
    (∑ r : Sitio d L,
      |(siteLaw suTrace (siteUpdate U r (g r)) s β (suSiteHaar (N:=N) d)).real (A r) -
       (siteLaw suTrace U s β (suSiteHaar (N:=N) d)).real (A r)|) ≤
      ((1+d+d+d*d : ℕ):ℝ) *
        (1-Real.exp (-(|β| *(6*(Fintype.card N:ℝ)*(d:ℝ)^2)))) := by
  classical
  let F := fun r : Sitio d L =>
      |(siteLaw suTrace (siteUpdate U r (g r)) s β (suSiteHaar (N:=N) d)).real (A r) -
       (siteLaw suTrace U s β (suSiteHaar (N:=N) d)).real (A r)|
  let C := 1-Real.exp (-(|β| *(6*(Fintype.card N:ℝ)*(d:ℝ)^2)))
  have hC : 0 ≤ C := by
    dsimp [C]
    have he := Real.exp_le_one_iff.mpr (show -(|β| *(6*(Fintype.card N:ℝ)*(d:ℝ)^2)) ≤ 0 from neg_nonpos.mpr (by positivity))
    linarith
  change (∑ r, F r) ≤ _
  have hsum : ∑ r ∈ neighborhoodEnvelope s, F r = ∑ r, F r := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    dsimp [F]
    rw [actual_remote_site_update_zero_influence U s r β (g r) hr]
    simp
  rw [← hsum]
  calc
    _ ≤ ∑ r ∈ neighborhoodEnvelope s, C := by
      apply Finset.sum_le_sum
      intro r _
      exact actual_suWilson_conditional_influence (siteUpdate U r (g r)) U s β (A r) (hA r)
    _ = ((neighborhoodEnvelope s).card:ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast neighborhoodEnvelope_card s) hC

theorem actual_suWilson_influence_row_lt_one_4d
    (U : Elos 4 L (SU N)) (s : Sitio 4 L) (β : ℝ)
    (g : Sitio 4 L → Fin 4 → SU N) (A : Sitio 4 L → Set (Fin 4 → SU N))
    (hA : ∀ r, MeasurableSet (A r))
    (hβ : 2400*(Fintype.card N:ℝ)*|β| < 1) :
    (∑ r : Sitio 4 L,
      |(siteLaw suTrace (siteUpdate U r (g r)) s β (suSiteHaar (N:=N) 4)).real (A r) -
       (siteLaw suTrace U s β (suSiteHaar (N:=N) 4)).real (A r)|) < 1 := by
  apply (actual_suWilson_influence_row U s β g A hA).trans_lt
  have h := Real.add_one_le_exp (-(|β| *(6*(Fintype.card N:ℝ)*(4:ℝ)^2)))
  norm_num at h ⊢
  linarith [show 25*(|β| *(6*(Fintype.card N:ℝ)*16)) = 2400*(Fintype.card N:ℝ)*|β| by ring]

#print axioms actual_suWilson_influence_row_lt_one_4d
#print axioms actual_remote_site_update_zero_influence
#print axioms actual_suWilson_influence_row
end ATK.SpecialUnitaryWilsonProducer

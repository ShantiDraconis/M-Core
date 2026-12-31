import ATK.WilsonOffDiagonalAction535
import ATK.WilsonNeighborhoodBudget20261231
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual 4D normalized SU(N) event influence with zero center and
diagonal differences removed. The new exponent is 72 N |β|, the row
contains at most 20 affecting sites (including periodic collisions),
and the exact sufficient threshold is 72 N |β| < log(20/19). -/
open MeasureTheory
open ATK.BaseWilsonMedida ATK.BaseRedeCalibre ATK.SpecialUnitaryWilsonProducer
namespace ATK.SpecialUnitaryWilsonProducer
variable {N : Type*} [Fintype N] [DecidableEq N]
attribute [local instance] suLocalMS suLocalBorel suLocalInv
  matrixLocalSecondCountable suLocalSecondCountable suLocalT2 suLocalTopGroup
variable {L : ℕ} [NeZero L]

noncomputable def offdiagEnvelope (s : Sitio 4 L) : Finset (Sitio 4 L) := by
  classical
  exact ((Finset.univ : Finset (Fin 4)).image (fun i => s+e i)) ∪
    ((Finset.univ : Finset (Fin 4)).image (fun i => s-e i)) ∪
    (((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2)).image
      (fun p => s-e p.1+e p.2))

theorem offdiagEnvelope_card (s : Sitio 4 L) : (offdiagEnvelope s).card ≤ 20 := by
  classical
  let A : Finset (Sitio 4 L) := Finset.univ.image (fun i : Fin 4 => s+e i)
  let B : Finset (Sitio 4 L) := Finset.univ.image (fun i : Fin 4 => s-e i)
  let C : Finset (Sitio 4 L) := ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
    (fun p => p.1 ≠ p.2)).image (fun p => s-e p.1+e p.2)
  change (A ∪ B ∪ C).card ≤ 20
  have hA : A.card ≤ 4 := Finset.card_image_le.trans (by simp)
  have hB : B.card ≤ 4 := Finset.card_image_le.trans (by simp)
  have hC0 : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2)).card = 12 := by decide
  have hC : C.card ≤ 12 := Finset.card_image_le.trans (by rw [hC0])
  have hAB := Finset.card_union_le A B
  have hABC := Finset.card_union_le (A ∪ B) C
  omega

theorem offdiagEnvelope_covers_noncenter (s y : Sitio 4 L)
    (hy : y ∈ siteNeighborhood s) (hne : y ≠ s) : y ∈ offdiagEnvelope s := by
  classical
  have h := site_mem_neighborhoodEnvelope s y hy
  unfold neighborhoodEnvelope at h
  simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_image,
    Finset.mem_univ,true_and] at h
  unfold offdiagEnvelope
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_filter,
    Finset.mem_univ,true_and]
  rcases h with ((hh|hp)|hn)|hd
  · exact False.elim (hne hh)
  · exact Or.inl (Or.inl hp)
  · exact Or.inl (Or.inr hn)
  · obtain ⟨p,hp⟩ := hd
    have hne' : p.1 ≠ p.2 := by
      intro he
      apply hne
      rw [← hp,he,sub_add_cancel]
    exact Or.inr ⟨p,hne',hp⟩

theorem actual_suWilson_offdiag_conditional_influence
    (U V : Elos 4 L (SU N)) (s : Sitio 4 L) (β : ℝ)
    (A : Set (Fin 4 → SU N)) (hA : MeasurableSet A) :
    |(siteLaw suTrace U s β (suSiteHaar (N:=N) 4)).real A -
      (siteLaw suTrace V s β (suSiteHaar (N:=N) 4)).real A| ≤
      1-Real.exp (-(72*(Fintype.card N:ℝ)*|β|)) := by
  letI := suSiteHaar_probability (N:=N) (d:=4)
  have h := wilson_siteLaw_offdiag_influence suTrace suTrace_measurable
    (Fintype.card N) (by positivity) suTrace_abs U V s β (suSiteHaar (N:=N) 4) A hA
  norm_num at h
  convert h using 3 <;> ring

/-- The old neighborhood includes center and degenerate diagonal terms;
this exact zero influence statement holds for the original site law even
at small periodic lengths. -/
theorem actual_suWilson_non_envelope_zero
    (U : Elos 4 L (SU N)) (s r : Sitio 4 L) (β : ℝ)
    (g : Fin 4 → SU N) (hr : r ∉ offdiagEnvelope s) :
    siteLaw suTrace (siteUpdate U r g) s β (suSiteHaar (N:=N) 4) =
      siteLaw suTrace U s β (suSiteHaar (N:=N) 4) := by
  apply actual_suWilson_conditional_locality
  intro y hy hne k
  have hne' : y ≠ r := fun he => hr (he ▸ offdiagEnvelope_covers_noncenter s y hy hne)
  simp [siteUpdate,hne']

theorem actual_suWilson_offdiag_row
    (U : Elos 4 L (SU N)) (s : Sitio 4 L) (β : ℝ)
    (g : Sitio 4 L → Fin 4 → SU N) (A : Sitio 4 L → Set (Fin 4 → SU N))
    (hA : ∀ r, MeasurableSet (A r)) :
    (∑ r : Sitio 4 L,
      |(siteLaw suTrace (siteUpdate U r (g r)) s β (suSiteHaar (N:=N) 4)).real (A r) -
       (siteLaw suTrace U s β (suSiteHaar (N:=N) 4)).real (A r)|) ≤
      20*(1-Real.exp (-(72*(Fintype.card N:ℝ)*|β|))) := by
  classical
  let F := fun r : Sitio 4 L =>
      |(siteLaw suTrace (siteUpdate U r (g r)) s β (suSiteHaar (N:=N) 4)).real (A r) -
       (siteLaw suTrace U s β (suSiteHaar (N:=N) 4)).real (A r)|
  let C := 1-Real.exp (-(72*(Fintype.card N:ℝ)*|β|))
  have hC : 0≤C := by
    dsimp [C]
    have he := Real.exp_le_one_iff.mpr (show -(72*(Fintype.card N:ℝ)*|β|)≤0 from
      neg_nonpos.mpr (by positivity))
    linarith
  change (∑ r, F r) ≤ _
  have hsum : ∑ r ∈ offdiagEnvelope s, F r = ∑ r, F r := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    dsimp [F]
    rw [actual_suWilson_non_envelope_zero U s r β (g r) hr]
    simp
  rw [← hsum]
  calc
    _ ≤ ∑ r ∈ offdiagEnvelope s, C := by
      apply Finset.sum_le_sum
      intro r _
      exact actual_suWilson_offdiag_conditional_influence
        (siteUpdate U r (g r)) U s β (A r) (hA r)
    _ = ((offdiagEnvelope s).card:ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast offdiagEnvelope_card s) hC

/-- Exact strict high-temperature threshold for this improved upper bound.
It is an equivalence of the bound, not a proof of continuum spectral gap. -/
theorem offdiag_row_bound_lt_one_iff (β : ℝ) :
    20*(1-Real.exp (-(72*(Fintype.card N:ℝ)*|β|))) < 1 ↔
      72*(Fintype.card N:ℝ)*|β| < Real.log (20/19 : ℝ) := by
  let x := 72*(Fintype.card N:ℝ)*|β|
  change 20*(1-Real.exp (-x)) < 1 ↔ x < Real.log (20/19 : ℝ)
  have he : Real.exp (Real.log (19/20:ℝ)) = 19/20 := Real.exp_log (by norm_num)
  have hlog : Real.log (19/20:ℝ) = -Real.log (20/19:ℝ) := by
    rw [← Real.log_inv]
    norm_num
  constructor
  · intro h
    have hp : (19/20:ℝ) < Real.exp (-x) := by linarith
    rw [← he,Real.exp_lt_exp] at hp
    rw [hlog] at hp
    linarith
  · intro h
    have hp : Real.log (19/20:ℝ) < -x := by rw [hlog]; linarith
    have ht := Real.exp_lt_exp.mpr hp
    rw [he] at ht
    linarith

theorem actual_suWilson_offdiag_row_lt_one
    (U : Elos 4 L (SU N)) (s : Sitio 4 L) (β : ℝ)
    (g : Sitio 4 L → Fin 4 → SU N) (A : Sitio 4 L → Set (Fin 4 → SU N))
    (hA : ∀ r, MeasurableSet (A r))
    (hβ : 72*(Fintype.card N:ℝ)*|β| < Real.log (20/19:ℝ)) :
    (∑ r : Sitio 4 L,
      |(siteLaw suTrace (siteUpdate U r (g r)) s β (suSiteHaar (N:=N) 4)).real (A r) -
       (siteLaw suTrace U s β (suSiteHaar (N:=N) 4)).real (A r)|) < 1 :=
  (actual_suWilson_offdiag_row U s β g A hA).trans_lt
    ((offdiag_row_bound_lt_one_iff (N:=N) β).mpr hβ)

/-- Explicit rational strong-coupling sufficient condition. The previous
row bound used 2400 N |β| < 1; this native off-diagonal bound needs only
1440 N |β| < 1, without imposing distinct periodic neighbors. -/
theorem actual_suWilson_offdiag_row_lt_one_linear
    (U : Elos 4 L (SU N)) (s : Sitio 4 L) (β : ℝ)
    (g : Sitio 4 L → Fin 4 → SU N) (A : Sitio 4 L → Set (Fin 4 → SU N))
    (hA : ∀ r, MeasurableSet (A r))
    (hβ : 1440*(Fintype.card N:ℝ)*|β| < 1) :
    (∑ r : Sitio 4 L,
      |(siteLaw suTrace (siteUpdate U r (g r)) s β (suSiteHaar (N:=N) 4)).real (A r) -
       (siteLaw suTrace U s β (suSiteHaar (N:=N) 4)).real (A r)|) < 1 := by
  apply (actual_suWilson_offdiag_row U s β g A hA).trans_lt
  have hx := Real.add_one_le_exp (-(72*(Fintype.card N:ℝ)*|β|))
  linarith [show 20*(72*(Fintype.card N:ℝ)*|β|) =
    1440*(Fintype.card N:ℝ)*|β| by ring]

#print axioms offdiagEnvelope_card
#print axioms offdiagEnvelope_covers_noncenter
#print axioms actual_suWilson_offdiag_conditional_influence
#print axioms actual_suWilson_non_envelope_zero
#print axioms actual_suWilson_offdiag_row
#print axioms offdiag_row_bound_lt_one_iff
#print axioms actual_suWilson_offdiag_row_lt_one
#print axioms actual_suWilson_offdiag_row_lt_one_linear
end ATK.SpecialUnitaryWilsonProducer

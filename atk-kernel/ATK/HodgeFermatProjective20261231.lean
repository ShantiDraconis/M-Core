import ATK.HodgeCyclicCoverLocal20261231
import ATK.HodgeProjectiveRay20261230

open MvPolynomial Topology Set Filter AlgebraicGeometry CategoryTheory
open ATK.HodgeAnalitico ATK.HodgeOficial ATK.HodgeProjectiveRay20261230
open ATK.HodgeCyclicCoverConnected20261231 ATK.HodgeCyclicCoverLocal20261231
open ATK.HodgeLinearProjective20261230
open ATK.HodgeComponentsZero20261230 ATK.HodgeDegreeZeroClassMap20261230
open ATK.HodgeComponentsZeroResidual20261230
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

namespace ATK.HodgeFermatProjective20261231
noncomputable section
set_option linter.all false
variable {N : ℕ} (d : ℕ)

abbrev Rest (j : Fin (N+1)) := {i : Fin (N+1) // i ≠ j}

abbrev Base (j : Fin (N+1)) := {z : Rest j → ℂ // z ≠ 0}

abbrev Cone := {v : V N // v ≠ 0 ∧ ∑ i, v i ^ d = 0}

def branch (j : Fin (N+1)) (z : Base j) : ℂ := -∑ i, z.1 i ^ d

theorem branch_continuous (j : Fin (N+1)) : Continuous (branch d j) := by
  unfold branch
  exact (continuous_finset_sum _ (fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).pow d)).neg

def insert (j : Fin (N+1)) (x : ℂ) (z : Rest j → ℂ) : V N :=
  fun i => if h : i = j then x else z ⟨i,h⟩

@[simp] theorem insert_pivot (j : Fin (N+1)) (x : ℂ) (z : Rest j → ℂ) :
    insert j x z j = x := by simp [insert]

@[simp] theorem insert_rest (j : Fin (N+1)) (x : ℂ) (z : Rest j → ℂ) (i : Rest j) :
    insert j x z i.1 = z i := by simp [insert,i.2]

theorem insert_eta (j : Fin (N+1)) (v : V N) :
    insert j (v j) (fun i => v i.1) = v := by
  funext i
  by_cases h : i = j
  · subst i; simp
  · simp [insert,h]

theorem sum_split (j : Fin (N+1)) (v : V N) :
    ∑ i, v i ^ d = v j ^ d + ∑ i : Rest j, v i.1 ^ d := by
  calc
    ∑ i, v i ^ d = ∑ i : Option (Rest j), v (Equiv.optionSubtypeNe j i) ^ d :=
      Fintype.sum_equiv (Equiv.optionSubtypeNe j).symm _ _ (fun i => congrArg (fun k => v k ^ d) ((Equiv.optionSubtypeNe j).apply_symm_apply i).symm)
    _ = _ := by simp [Fintype.sum_option]

theorem rest_ne_zero (j : Fin (N+1)) (v : Cone (N := N) d) :
    (fun i : Rest j => v.1 i.1) ≠ 0 := by
  intro hz
  have hsum := v.2.2
  rw [sum_split d j] at hsum
  have hzero : ∑ i : Rest j, v.1 i.1 ^ d = 0 := by
    have hd : d ≠ 0 := by
      intro h
      have h' : (((N+1) : ℕ) : ℂ) = 0 := by simpa [h] using v.2.2
      exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)) h'
    change ∑ i : Rest j, (fun i : Rest j => v.1 i.1) i ^ d = 0
    rw [hz]
    simp [hd]
  rw [hzero,add_zero] at hsum
  have hj := eq_zero_of_pow_eq_zero hsum
  apply v.2.1
  funext i
  by_cases hi : i = j
  · subst i; exact hj
  · exact congrFun hz ⟨i,hi⟩

def toCover (j : Fin (N+1)) (v : Cone (N := N) d) :
    CyclicCover d (branch d j) := by
  refine ⟨(v.1 j,⟨fun i : Rest j => v.1 i.1,rest_ne_zero d j v⟩),?_⟩
  have h := v.2.2
  rw [sum_split d j] at h
  change v.1 j ^ d = -(∑ i : Rest j, v.1 i.1 ^ d)
  exact eq_neg_of_add_eq_zero_left h

def fromCover (j : Fin (N+1)) (p : CyclicCover d (branch d j)) :
    Cone (N := N) d := by
  refine ⟨insert j p.1.1 p.1.2.1,?_,?_⟩
  · intro h
    exact p.1.2.2 (funext (fun i => by simpa using congrFun h i.1))
  · rw [sum_split d j,insert_pivot]
    simp only [insert_rest]
    change p.1.1 ^ d + ∑ i, p.1.2.1 i ^ d = 0
    rw [p.2]
    simp [branch]

/-- A single Fermat cone has a genuine local-coordinate cover presentation
for every pivot coordinate, not merely a preferred nonvanishing one. -/
def coverHomeomorph (j : Fin (N+1)) :
    CyclicCover d (branch d j) ≃ₜ Cone (N := N) d where
  toFun := fromCover d j
  invFun := toCover d j
  left_inv := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · change insert j p.1.1 p.1.2.1 j = p.1.1
      simp
    · apply Subtype.ext
      funext i
      change insert j p.1.1 p.1.2.1 i.1 = p.1.2.1 i
      simp
  right_inv := by
    intro v
    apply Subtype.ext
    exact insert_eta j v.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases hi : i = j
    · subst i
      simpa [fromCover,Function.comp_def] using continuous_fst.comp
        (continuous_subtype_val : Continuous (Subtype.val : CyclicCover d (branch d j) → ℂ × Base j))
    · change Continuous fun p : CyclicCover d (branch d j) => insert j p.1.1 p.1.2.1 i
      simp only [insert,hi,dite_false]
      exact (continuous_apply (⟨i,hi⟩ : Rest j)).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (continuous_apply j).comp continuous_subtype_val
    · apply Continuous.subtype_mk
      exact continuous_pi fun i => (continuous_apply i.1).comp continuous_subtype_val

theorem rest_nonempty (hN : 0 < N) (j : Fin (N+1)) : Nonempty (Rest j) := by
  letI : Nontrivial (Fin (N+1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp [hN])
  obtain ⟨i,hi⟩ := exists_ne j
  exact ⟨⟨i,hi⟩⟩

/-- At every nonzero vector, choose an actual nonzero pivot and its inverse
power chart. Thus every Fermat cone point has a local path-connected
neighborhood, with no assumption on its analytic component. -/
theorem fermatCone_locallyPathConnected (hN : 0 < N) (hd : 0 < d) :
    LocallyPathConnectedSpace (Cone (N := N) d) := by
  classical
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro v U hU hvU
  obtain ⟨j,hj⟩ : ∃ j, v.1 j ≠ 0 := by
    by_contra! h; exact v.2.1 (funext h)
  letI : Nonempty (Rest j) := rest_nonempty hN j
  letI : PathConnectedSpace (Base j) := punctured_complex_pathConnected
  letI : LocallyPathConnectedSpace (Base j) :=
    (isOpen_ne : IsOpen {z : Rest j → ℂ | z ≠ 0}).locallyPathConnectedSpace
  let e := coverHomeomorph d j
  let p := e.symm v
  have hp : p.1.1 ≠ 0 := hj
  have hpU : p ∈ e ⁻¹' U := by
    change e (e.symm v) ∈ U
    simpa using hvU
  have hcover := cover_pathComponentIn_mem_nhds_of_nonzero d hd (branch d j)
    (branch_continuous d j) p hp (e ⁻¹' U) (hU.preimage e.continuous) hpU
  obtain ⟨T,hTsub,hTopen,hpT⟩ := mem_nhds_iff.mp hcover
  have hvT : v ∈ e '' T := ⟨p,hpT,e.apply_symm_apply v⟩
  have hvPath : v ∈ e '' pathComponentIn (e ⁻¹' U) p :=
    ⟨p,mem_pathComponentIn_self hpU,e.apply_symm_apply v⟩
  apply Filter.mem_of_superset ((e.isOpenMap _ hTopen).mem_nhds hvT)
  exact (Set.image_mono hTsub).trans
    (((isPathConnected_pathComponentIn hpU).image e.continuous).subset_pathComponentIn hvPath
      ((Set.image_mono pathComponentIn_subset).trans (Set.image_preimage_subset _ _)))

/-- A genuine nonzero branch point exists whenever at least two other
coordinates are present. A degree-d root of -1 is supplied by Mathlib's
surjective power map. -/
theorem fermat_branchPoint (hd : 0 < d) (j : Fin (N+1))
    (a b : Rest j) (hab : a ≠ b) :
    ∃ z : Base j, branch d j z = 0 := by
  classical
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨r,hr⟩ := (Complex.isOpenQuotientMap_pow d).surjective (-1)
  let z : Rest j → ℂ := fun i => if i=a then 1 else if i=b then r else 0
  have hz : z ≠ 0 := by
    intro h
    have hh := congrFun h a
    simp [z] at hh
  refine ⟨⟨z,hz⟩,?_⟩
  unfold branch
  change -(∑ i, z i ^ d) = 0
  have hs : ∑ i, z i ^ d = (∑ i : Rest j, if i=a then (1:ℂ) else 0) +
      ∑ i : Rest j, if i=b then (-1:ℂ) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hia : i=a
    · subst i; simp [z,hab]
    · by_cases hib : i=b
      · subst i; simp [z,Ne.symm hab,hr]
      · simp [z,hia,hib,Nat.ne_of_gt hd]
  rw [hs]
  simp

theorem fermatCone_pathConnected (hN : 2 ≤ N) (hd : 0 < d) :
    PathConnectedSpace (Cone (N := N) d) := by
  classical
  let j : Fin (N+1) := 0
  let a : Rest j := ⟨⟨1,by omega⟩,by simp [j]⟩
  let b : Rest j := ⟨⟨2,by omega⟩,by simp [j]⟩
  have hab : a ≠ b := by intro h; have h' := congrArg (fun x : Rest j => x.1.val) h; simp [a,b] at h'
  letI : Nonempty (Rest j) := ⟨a⟩
  letI : PathConnectedSpace (Base j) := punctured_complex_pathConnected
  obtain ⟨z,hz⟩ := fermat_branchPoint d hd j a b hab
  letI : ConnectedSpace (CyclicCover d (branch d j)) :=
    connected_cyclicCover d hd (branch d j) (branch_continuous d j) z hz
  letI : ConnectedSpace (Cone (N := N) d) :=
    (coverHomeomorph d j).surjective.connectedSpace (coverHomeomorph d j).continuous
  letI := fermatCone_locallyPathConnected d (by omega : 0 < N) hd
  exact PathConnectedSpace.of_locallyPathConnectedSpace

def fermatPolynomial : MvPolynomial (Fin (N+1)) ℂ := ∑ i, X i ^ d

def fermatIdeal : Ideal (MvPolynomial (Fin (N+1)) ℂ) := Ideal.span {fermatPolynomial (N := N) d}

theorem fermatPolynomial_homogeneous : (fermatPolynomial (N := N) d).IsHomogeneous d := by
  unfold fermatPolynomial
  exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i d)

theorem fermatIdeal_homogeneous :
    (fermatIdeal (N := N) d).IsHomogeneous (homogeneousSubmodule (Fin (N+1)) ℂ) := by
  unfold fermatIdeal
  apply Ideal.homogeneous_span
  intro p hp
  rw [Set.mem_singleton_iff.mp hp]
  exact ⟨d,fermatPolynomial_homogeneous d⟩

theorem mk_mem_fermat_iff (v : V N) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Zeros (fermatIdeal (N := N) d) ↔ ∑ i, v i ^ d = 0 := by
  rw [mem_zeros_mk]
  have hev : eval v (fermatPolynomial d) = ∑ i, v i ^ d := by simp [fermatPolynomial]
  constructor
  · intro h
    have hh := h _ (Ideal.subset_span (Set.mem_singleton _)) d (fermatPolynomial_homogeneous d)
    rw [hev] at hh
    exact hh
  · intro h
    have hk : fermatIdeal (N := N) d ≤ RingHom.ker (eval v) := by
      rw [fermatIdeal,Ideal.span_le]
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      change fermatPolynomial d ∈ RingHom.ker (eval v)
      rw [RingHom.mem_ker,hev]
      exact h
    intro f hf _ _
    exact RingHom.mem_ker.mp (hk hf)

/-- Arbitrary degree Fermat projective hypersurfaces in P^N, N≥2, are
path-connected in the explicit native classical analytic topology. -/
theorem fermatProjective_pathConnected (hN : 2 ≤ N) (hd : 0 < d) :
    PathConnectedSpace (Zeros (fermatIdeal (N := N) d)) := by
  letI := fermatCone_pathConnected d hN hd
  let g : Cone (N := N) d → Zeros (fermatIdeal (N := N) d) := fun v =>
    ⟨Projectivization.mk ℂ v.1 v.2.1,(mk_mem_fermat_iff d _ _).mpr v.2.2⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    apply (continuous_mk' N).comp
    exact continuous_subtype_val.subtype_mk _
  have hs : Function.Surjective g := by
    intro p
    let v := p.1.rep
    have hv : v ≠ 0 := p.1.rep_nonzero
    have hp : Projectivization.mk ℂ v hv = p.1 := p.1.mk_rep
    have he := (mk_mem_fermat_iff d v hv).mp (hp.symm ▸ p.2)
    exact ⟨⟨v,hv,he⟩,Subtype.ext hp⟩
  exact hs.pathConnectedSpace hg

theorem embedded_fermat_pathConnected (hN : 2 ≤ N) (hd : 0 < d)
    (W : VariedadeProjetivaLisa) (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i]
    (h : Set.range i = ProjectiveSpectrum.zeroLocus
      (homogeneousSubmodule (Fin (N+1)) ℂ) (fermatIdeal (N := N) d)) :
    PathConnectedSpace (Zeros (embeddingIdeal W N i).toIdeal) := by
  change Set.range (fun x : W.X => (show ProjectiveSpectrum
      (homogeneousSubmodule (Fin (N+1)) ℂ) from i x)) = _ at h
  have heq : Zeros (embeddingIdeal W N i).toIdeal = Zeros (fermatIdeal (N := N) d) :=
    (embeddedRay_preimage W N i).symm.trans
      ((congrArg (Set.preimage (analyticToSpectrum (N := N))) h).trans
        (analyticToSpectrum_zeroLocus _ (fermatIdeal_homogeneous d)))
  rw [heq]
  exact fermatProjective_pathConnected d hN hd

#print axioms sum_split
#print axioms rest_ne_zero
#print axioms coverHomeomorph
#print axioms fermatCone_locallyPathConnected
#print axioms fermat_branchPoint
#print axioms fermatCone_pathConnected
#print axioms fermatPolynomial_homogeneous
#print axioms fermatIdeal_homogeneous
#print axioms mk_mem_fermat_iff
#print axioms fermatProjective_pathConnected
#print axioms embedded_fermat_pathConnected
end
end ATK.HodgeFermatProjective20261231

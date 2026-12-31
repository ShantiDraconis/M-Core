import ATK.HodgeCyclicCoverConnected20261231
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Connected.LocallyPathConnected

open Set Topology Filter
open ATK.HodgeCyclicCoverConnected20261231
namespace ATK.HodgeCyclicCoverLocal20261231
noncomputable section

/-- Every point lying on a nonzero sheet of a cyclic cover has arbitrarily
small open path-connected neighborhoods. The inverse chart is supplied by
the actual complex power covering map; it is not an assumed local model. -/
theorem cover_pathComponentIn_mem_nhds_of_nonzero
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (d : ℕ) (hd : 0 < d) (f : X → ℂ) (hf : Continuous f)
    (p : CyclicCover d f) (hp : p.1.1 ≠ 0)
    (S : Set (CyclicCover d f)) (hS : IsOpen S) (hpS : p ∈ S) :
    pathComponentIn S p ∈ 𝓝 p := by
  classical
  have hdn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hpow : p.1.1 ∈ (fun z : ℂ => z^d) ⁻¹' ({0}ᶜ : Set ℂ) := by
    simpa using pow_ne_zero d hp
  obtain ⟨ch,hsrc,he⟩ := (isCoveringMapOn_npow d hdn).isLocalHomeomorphOn _ hpow
  let B := f ⁻¹' ch.target
  have hB : IsOpen B := ch.open_target.preimage hf
  have hpB : p.1.2 ∈ B := by
    change f p.1.2 ∈ ch.target
    rw [← p.2,congrFun he]
    exact ch.map_source hsrc
  let g : B → CyclicCover d f := fun x =>
    ⟨(ch.symm (f x.1),x.1), by
      rw [congrFun he]
      exact ch.right_inv x.2⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact ch.symm.continuousOn.comp_continuous (hf.comp continuous_subtype_val)
        (fun x => x.2)
    · exact continuous_subtype_val
  have g_source (x : B) : (g x).1.1 ∈ ch.source := ch.map_target x.2
  have g_inverse (q : CyclicCover d f) (hq : q.1.1 ∈ ch.source)
      (hqB : q.1.2 ∈ B) : g ⟨q.1.2,hqB⟩ = q := by
    apply Subtype.ext
    apply Prod.ext
    · change ch.symm (f q.1.2) = q.1.1
      rw [← q.2,congrFun he]
      exact ch.left_inv hq
    · rfl
  have hgp : g ⟨p.1.2,hpB⟩ = p := g_inverse p hsrc hpB
  have hgOpen : IsOpenMap g := by
    intro T hT
    have hEq : g '' T =
        {q : CyclicCover d f | q.1.1 ∈ ch.source} ∩
          coverProjection ⁻¹' (Subtype.val '' T) := by
      ext q
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨g_source x,⟨x,hx,rfl⟩⟩
      · rintro ⟨hq,⟨x,hx,hxe⟩⟩
        have hxval : x.1 = q.1.2 := hxe
        have hqB : q.1.2 ∈ B := hxval ▸ x.2
        exact ⟨x,hx,(congrArg g (Subtype.ext hxval)).trans (g_inverse q hq hqB)⟩
    rw [hEq]
    exact (ch.open_source.preimage (continuous_fst.comp continuous_subtype_val)).inter
      ((hB.isOpenMap_subtype_val T hT).preimage
        (continuous_snd.comp continuous_subtype_val))
  letI : LocallyPathConnectedSpace B := hB.locallyPathConnectedSpace
  let x : B := ⟨p.1.2,hpB⟩
  have hxS : x ∈ g ⁻¹' S := by
    change g x ∈ S
    rw [show g x = p from hgp]
    exact hpS
  have hN : g ⁻¹' S ∈ 𝓝 x := (hS.preimage hg).mem_nhds hxS
  obtain ⟨T,⟨hT, hxT,hTp⟩,hTS⟩ :=
    (isOpen_isPathConnected_basis x).mem_iff.mp hN
  have hpT : p ∈ g '' T := ⟨x,hxT,hgp⟩
  apply Filter.mem_of_superset ((hgOpen T hT).mem_nhds hpT)
  exact (hTp.image hg).subset_pathComponentIn hpT
    ((Set.image_mono hTS).trans (Set.image_preimage_subset _ _))

#print axioms cover_pathComponentIn_mem_nhds_of_nonzero
end
end ATK.HodgeCyclicCoverLocal20261231

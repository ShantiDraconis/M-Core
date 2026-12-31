import ATK.HodgeAffineEvaluationTopology20261231
open AlgebraicGeometry CategoryTheory Topology
open ATK.HodgeOficial ATK.HodgeProjectiveRay20261230 ATK.HodgeSubmersiveAnalytic20261230
open ATK.HodgeAffinePointTransport20261231 ATK.HodgeAffineEvaluationTopology20261231
namespace ATK.HodgeGlobalEvaluation20261231
noncomputable section
variable (W : VariedadeProjetivaLisa)
local instance localSectionAlgebra (U : W.X.Opens) : Algebra ℂ Γ(W.X,U) := (localBaseMap W U).toAlgebra
abbrev Chart (U : W.X.Opens) :=
  @ComplexPoint Γ(W.X,U) _ (localBaseMap W U).toAlgebra

def CanonicalPoint := projectiveAnalytification W

def point (U : W.X.Opens) (hU : IsAffineOpen U) (e : Chart W U) : CanonicalPoint W :=
  (affinePointBackward W U hU e.hom).1

theorem point_injective (U : W.X.Opens) (hU : IsAffineOpen U) :
    Function.Injective (point W U hU) := by
  intro x y hxy
  have hh : affinePointBackward W U hU x.hom = affinePointBackward W U hU y.hom := Subtype.ext hxy
  have h := (affinePointEquiv W U hU).symm.injective hh
  cases x; cases y
  congr

theorem point_mem (U : W.X.Opens) (hU : IsAffineOpen U) (e : Chart W U) :
    projectiveAnalytification_toScheme W (point W U hU e) ∈ U :=
  (affinePointBackward W U hU e.hom).2

def eval (U : W.X.Opens) (hU : IsAffineOpen U) (p : CanonicalPoint W)
    (hp : projectiveAnalytification_toScheme W p ∈ U) : Chart W U :=
  ⟨affinePointForward W U hU ⟨p,hp⟩⟩

theorem point_eval (U : W.X.Opens) (hU : IsAffineOpen U) (p : CanonicalPoint W)
    (hp : projectiveAnalytification_toScheme W p ∈ U) : point W U hU (eval W U hU p hp) = p :=
  congrArg Subtype.val ((affinePointEquiv W U hU).symm_apply_apply ⟨p,hp⟩)

theorem eval_point (U : W.X.Opens) (hU : IsAffineOpen U) (e : Chart W U) :
    eval W U hU (point W U hU e) (point_mem W U hU e) = e := by
  apply congrArg ComplexPoint.mk
  exact (affinePointEquiv W U hU).apply_symm_apply e.hom

def restrict (U V : W.X.Opens) (h : V ≤ U) (e : Chart W V) : Chart W U := by
  letI := (localBaseMap W U).toAlgebra
  letI := (localBaseMap W V).toAlgebra
  refine ⟨e.hom.comp {toRingHom := (W.X.presheaf.map (homOfLE h).op).hom, commutes' := ?_}⟩
  intro r
  exact DFunLike.congr_fun (localBaseMap_restrict W U V h) r

theorem restrict_continuous (U V : W.X.Opens) (h : V ≤ U) :
    Continuous (restrict W U V h) := by
  rw [continuous_complexPoint_iff]
  intro r
  exact continuous_evaluation ((W.X.presheaf.map (homOfLE h).op).hom r)

theorem eval_restrict (U V : W.X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (p : CanonicalPoint W) (hp : projectiveAnalytification_toScheme W p ∈ V) :
    restrict W U V h (eval W V hV p hp) = eval W U hU p (h hp) := by
  apply congrArg ComplexPoint.mk
  ext r
  change affinePointForward W V hV ⟨p,hp⟩ ((W.X.presheaf.map (homOfLE h).op).hom r) =
    affinePointForward W U hU ⟨p,h hp⟩ r
  rw [affinePointForward_eq_localPointAlgHom,affinePointForward_eq_localPointAlgHom]
  change ((localPointMorphism W p).appLE V ⊤ (localPointMorphism_mem W p V hp) ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom ((W.X.presheaf.map (homOfLE h).op).hom r) = _
  change ((W.X.presheaf.map (homOfLE h).op ≫
      (localPointMorphism W p).appLE V ⊤ (localPointMorphism_mem W p V hp)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom r = _
  rw [Scheme.Hom.map_appLE]
  rfl

theorem point_restrict (U V : W.X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (e : Chart W V) :
    point W U hU (restrict W U V h e) = point W V hV e := by
  calc
    _ = point W U hU (restrict W U V h (eval W V hV (point W V hV e) (point_mem W V hV e))) := by rw [eval_point]
    _ = _ := by rw [eval_restrict W U V hU hV h, point_eval]

theorem restrict_basicOpen_isOpenEmbedding (U : W.X.Opens) (hU : IsAffineOpen U)
    (f : Γ(W.X,U)) :
    IsOpenEmbedding (restrict W U (W.X.basicOpen f) (W.X.basicOpen_le f)) := by
  letI := (localBaseMap W U).toAlgebra
  letI := (localBaseMap W (W.X.basicOpen f)).toAlgebra
  let e := schemeBasicOpenHomeomorph W U hU f
  have he := (basicOpenPoints_isOpen f).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  exact he

theorem restrict_isOpenEmbedding_of_eq_basicOpen (V : W.X.Opens) (hV : IsAffineOpen V)
    (g : Γ(W.X,V)) (B : W.X.Opens) (h : B ≤ V) (he : B = W.X.basicOpen g) :
    IsOpenEmbedding (restrict W V B h) := by
  subst B
  exact restrict_basicOpen_isOpenEmbedding W V hV g

/-- Topology obtained from all genuine affine evaluation charts.  The carrier is
the original set of complex points, but we do not assert agreement with a
chosen embedding not known to be over the specified complex field. -/
@[instance_reducible] def globalTopology : TopologicalSpace (CanonicalPoint W) where
  IsOpen s := ∀ U (hU : IsAffineOpen U), IsOpen (point W U hU ⁻¹' s)
  isOpen_univ := by intro U hU; simp
  isOpen_inter := by intro s t hs ht U hU; exact (hs U hU).inter (ht U hU)
  isOpen_sUnion := by
    intro S hS U hU
    rw [Set.preimage_sUnion]
    exact isOpen_iUnion (fun s => isOpen_iUnion (fun hs => hS s hs U hU))

instance : TopologicalSpace (CanonicalPoint W) := globalTopology W

theorem point_continuous (U : W.X.Opens) (hU : IsAffineOpen U) :
    Continuous (point W U hU) :=
  continuous_def.mpr (fun s hs => hs U hU)

theorem point_isOpenMap (U : W.X.Opens) (hU : IsAffineOpen U) :
    IsOpenMap (point W U hU) := by
  intro s hs V hV
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with ⟨y,hy,hxy⟩
  let p := point W V hV x
  have hpU : projectiveAnalytification_toScheme W p ∈ U := by
    change projectiveAnalytification_toScheme W (point W V hV x) ∈ U
    rw [← hxy]; exact point_mem W U hU y
  have hpV : projectiveAnalytification_toScheme W p ∈ V := point_mem W V hV x
  obtain ⟨f,g,hfg,hpB⟩ := exists_basicOpen_le_affine_inter hU hV
    (projectiveAnalytification_toScheme W p) ⟨hpU,hpV⟩
  let B := W.X.basicOpen f
  have hB : IsAffineOpen B := hU.basicOpen f
  have hBU : B ≤ U := W.X.basicOpen_le f
  have hBV : B ≤ V := by change W.X.basicOpen f ≤ V; rw [hfg]; exact W.X.basicOpen_le g
  let w := eval W B hB p hpB
  have hu : point W U hU (restrict W U B hBU w) = p := by
    rw [point_restrict W U B hU hB, point_eval]
  have hv : point W V hV (restrict W V B hBV w) = p := by
    rw [point_restrict W V B hV hB, point_eval]
  have hwy : restrict W U B hBU w = y :=
    (point_injective W U hU) (hu.trans hxy.symm)
  have hwx : restrict W V B hBV w = x := (point_injective W V hV) hv
  have hOpen : IsOpenEmbedding (restrict W V B hBV) := by
    exact restrict_isOpenEmbedding_of_eq_basicOpen W V hV g B hBV hfg
  let S := restrict W V B hBV '' (restrict W U B hBU ⁻¹' s)
  have hS : IsOpen S := hOpen.isOpenMap _ (hs.preimage (restrict_continuous W U B hBU))
  have hxS : x ∈ S := ⟨w, by change restrict W U B hBU w ∈ s; rwa [hwy], hwx⟩
  apply Filter.mem_of_superset (hS.mem_nhds hxS)
  rintro z ⟨v,hv,hvz⟩
  refine ⟨restrict W U B hBU v,hv,?_⟩
  rw [point_restrict W U B hU hB, ← hvz, point_restrict W V B hV hB]

theorem point_isOpenEmbedding (U : W.X.Opens) (hU : IsAffineOpen U) :
    IsOpenEmbedding (point W U hU) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (point_continuous W U hU) (point_injective W U hU) (point_isOpenMap W U hU)

theorem point_range (U : W.X.Opens) (hU : IsAffineOpen U) :
    Set.range (point W U hU) = {p | projectiveAnalytification_toScheme W p ∈ U} := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact point_mem W U hU x
  · intro hp
    exact ⟨eval W U hU p hp,point_eval W U hU p hp⟩

theorem canonicalToScheme_continuous :
    Continuous (fun p : CanonicalPoint W => projectiveAnalytification_toScheme W p) := by
  -- Every Zariski open is a union of affine opens, whose point preimages are open.
  apply continuous_def.mpr
  intro s hs
  let U : W.X.Opens := ⟨s,hs⟩
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨_,⟨V,hV,rfl⟩,hpV,hVU⟩ := W.X.isBasis_affineOpens.exists_subset_of_mem_open hp hs
  have hV' : IsAffineOpen V := hV
  have hR := (point_isOpenMap W V hV').isOpen_range
  rw [point_range] at hR
  apply Filter.mem_of_superset (hR.mem_nhds hpV)
  exact fun q hq => hVU hq


/-- The actual smoothness field supplies local standard submersive
presentations, so all canonical points have path-connected open neighborhoods. -/
theorem canonical_locallyPathConnected : LocallyPathConnectedSpace (CanonicalPoint W) := by
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro p s hs hp
  let L := localPresentationAt W p
  letI := L.varsFintype
  letI := L.relsFintype
  letI := (localBaseMap W L.U).toAlgebra
  letI : LocallyPathConnectedSpace (Chart W L.U) := canonicalPoint_locallyPathConnected L.presentation
  let e := eval W L.U L.affine p L.mem
  have he := point_eval W L.U L.affine p L.mem
  let q := point W L.U L.affine
  have heq : q e = p := he
  have hs' : IsOpen (q ⁻¹' s) := hs.preimage (point_continuous W L.U L.affine)
  have he' : e ∈ q ⁻¹' s := by change q e ∈ s; rwa [heq]
  let T := pathComponentIn (q ⁻¹' s) e
  have hT : IsOpen T := hs'.pathComponentIn _
  have hqT : IsOpen (q '' T) := point_isOpenMap W L.U L.affine _ hT
  have hpqT : p ∈ q '' T := ⟨e, mem_pathComponentIn_self he', heq⟩
  apply Filter.mem_of_superset (hqT.mem_nhds hpqT)
  exact ((isPathConnected_pathComponentIn he').image (point_continuous W L.U L.affine)).subset_pathComponentIn
    hpqT ((Set.image_mono pathComponentIn_subset).trans (Set.image_preimage_subset _ _))

#print axioms CanonicalPoint
#print axioms Chart
#print axioms point
#print axioms point_injective
#print axioms point_mem
#print axioms eval
#print axioms point_eval
#print axioms eval_point
#print axioms restrict
#print axioms restrict_continuous
#print axioms eval_restrict
#print axioms point_restrict
#print axioms restrict_basicOpen_isOpenEmbedding
#print axioms restrict_isOpenEmbedding_of_eq_basicOpen
#print axioms globalTopology
#print axioms point_continuous
#print axioms point_isOpenMap
#print axioms point_isOpenEmbedding
#print axioms point_range
#print axioms canonicalToScheme_continuous
#print axioms canonical_locallyPathConnected
end
end ATK.HodgeGlobalEvaluation20261231


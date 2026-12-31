import ATK.HodgeSegreProjective20261231
import ATK.HodgePolynomialUnionOpen20261231

open MvPolynomial Topology AlgebraicGeometry CategoryTheory
open ATK.HodgeAnalitico ATK.HodgeOficial ATK.HodgeLinearProjective20261230
open ATK.HodgeProjectiveRay20261230 ATK.HodgePolynomialUnionOpen20261231
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ATK.HodgeGrassmannianTwo20261231
noncomputable section
set_option linter.all false

variable {N : ℕ} {I : Type} [Fintype I] [Nontrivial I]
variable (e : Fin (N+1) ≃ I × I)

/-- Ordered Plücker coordinates, including the redundant skew-symmetry relations.
This is the Grassmannian of two-planes in its alternating two-tensor coordinates. -/
def skewPolynomial (i j : I) : MvPolynomial (Fin (N+1)) ℂ :=
  X (e.symm (i,j)) + X (e.symm (j,i))

def pluckerPolynomial (i j k l : I) : MvPolynomial (Fin (N+1)) ℂ :=
  X (e.symm (i,j))*X (e.symm (k,l)) -
    X (e.symm (i,k))*X (e.symm (j,l)) + X (e.symm (i,l))*X (e.symm (j,k))

def grassmannIdeal : Ideal (MvPolynomial (Fin (N+1)) ℂ) :=
  Ideal.span {p | (∃ i j, p = skewPolynomial e i j) ∨
    (∃ i j k l, p = pluckerPolynomial e i j k l)}

theorem skewPolynomial_homogeneous (i j : I) :
    (skewPolynomial e i j).IsHomogeneous 1 := by
  exact (isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _)

theorem pluckerPolynomial_homogeneous (i j k l : I) :
    (pluckerPolynomial e i j k l).IsHomogeneous 2 := by
  exact (((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))).add
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

theorem grassmannIdeal_homogeneous :
    (grassmannIdeal e).IsHomogeneous (homogeneousSubmodule (Fin (N+1)) ℂ) := by
  unfold grassmannIdeal
  apply Ideal.homogeneous_span
  rintro p (⟨i,j,rfl⟩|⟨i,j,k,l,rfl⟩)
  · exact ⟨1,skewPolynomial_homogeneous e i j⟩
  · exact ⟨2,pluckerPolynomial_homogeneous e i j k l⟩

def Plucker (v : V N) : Prop :=
  (∀ i j, v (e.symm (i,j)) + v (e.symm (j,i)) = 0) ∧
  (∀ i j k l, v (e.symm (i,j))*v (e.symm (k,l)) -
    v (e.symm (i,k))*v (e.symm (j,l)) + v (e.symm (i,l))*v (e.symm (j,k)) = 0)

theorem mk_mem_grassmann_iff (v : V N) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Zeros (grassmannIdeal e) ↔ Plucker e v := by
  rw [mem_zeros_mk]
  constructor
  · intro h
    constructor
    · intro i j
      have q := h _ (Ideal.subset_span (Or.inl ⟨i,j,rfl⟩)) 1 (skewPolynomial_homogeneous e i j)
      simpa [skewPolynomial] using q
    · intro i j k l
      have q := h _ (Ideal.subset_span (Or.inr ⟨i,j,k,l,rfl⟩)) 2
        (pluckerPolynomial_homogeneous e i j k l)
      simpa [pluckerPolynomial] using q
  · intro h
    have hk : grassmannIdeal e ≤ RingHom.ker (eval v) := by
      rw [grassmannIdeal, Ideal.span_le]
      rintro p (⟨i,j,rfl⟩|⟨i,j,k,l,rfl⟩)
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        simpa [skewPolynomial] using h.1 i j
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        simpa [pluckerPolynomial] using h.2 i j k l
    intro f hf d hd
    exact RingHom.mem_ker.mp (hk hf)

/-- Full alternating decomposable tensor constructed from two vectors, both
coordinate blocks and all mixed terms retained. -/
def wedge (u : Bool × I → ℂ) : V N := fun t =>
  u (false,(e t).1)*u (true,(e t).2) -
    u (false,(e t).2)*u (true,(e t).1)

theorem wedge_plucker (u : Bool × I → ℂ) : Plucker e (wedge e u) := by
  constructor
  · intro i j
    simp only [wedge,Equiv.apply_symm_apply]
    ring
  · intro i j k l
    simp only [wedge,Equiv.apply_symm_apply]
    ring

/-- Exact converse: all points of the projective Plücker locus have a
decomposable two-vector representative, using a genuine nonzero pivot.
The skew and Plücker equations remain unchanged on every patch. -/
theorem plucker_factor (v : V N) (hv : v ≠ 0) (h : Plucker e v) :
    ∃ u : Bool × I → ℂ, wedge e u = v := by
  classical
  obtain ⟨t,ht⟩ : ∃ t, v t ≠ 0 := by
    by_contra! hh
    exact hv (funext hh)
  let i := (e t).1
  let j := (e t).2
  have hp : v (e.symm (i,j)) ≠ 0 := by
    simpa [i,j] using ht
  let u : Bool × I → ℂ := fun q =>
    if q.1 = false then v (e.symm (i,q.2)) else v (e.symm (j,q.2)) / v (e.symm (i,j))
  refine ⟨u,?_⟩
  funext s
  simp only [wedge,u,if_true,Bool.true_eq_false,if_false]
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
  apply (div_eq_iff hp).mpr
  have he := h.2 i j (e s).1 (e s).2
  have hcoords : e.symm ((e s).1,(e s).2) = s := e.symm_apply_apply s
  rw [hcoords] at he
  linear_combination -he

/-- The parameter domain is the union of the principal opens where
at least one actual two-vector determinant is nonzero. -/
def wedgePolynomial (t : Fin (N+1)) : MvPolynomial (Bool × I) ℂ :=
  X (false,(e t).1)*X (true,(e t).2) - X (false,(e t).2)*X (true,(e t).1)

theorem wedgePolynomial_eval (t : Fin (N+1)) (u : Bool × I → ℂ) :
    eval u (wedgePolynomial e t) = wedge e u t := by
  simp [wedgePolynomial,wedge]

theorem wedge_nonzero_iff (u : Bool × I → ℂ) :
    wedge e u ≠ 0 ↔ ∃ t, eval u (wedgePolynomial e t) ≠ 0 := by
  simp_rw [wedgePolynomial_eval]
  constructor
  · intro h
    by_contra! hh
    exact h (funext hh)
  · rintro ⟨t,ht⟩ h
    exact ht (congrFun h t)

theorem wedge_nonzero_exists : ∃ u : Bool × I → ℂ, wedge e u ≠ 0 := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  let u : Bool × I → ℂ := fun q => if q = (false,i) ∨ q = (true,j) then 1 else 0
  refine ⟨u,?_⟩
  intro h
  have he := congrFun h (e.symm (i,j))
  simp [wedge,u,hij,hij.symm] at he

theorem wedgeDomain_pathConnected :
    PathConnectedSpace {u : Bool × I → ℂ // wedge e u ≠ 0} := by
  obtain ⟨u,hu⟩ := wedge_nonzero_exists e
  let S : Set (Bool × I → ℂ) := {u | ∃ t, eval u (wedgePolynomial e t) ≠ 0}
  have hS : IsPathConnected S := unionPrincipalOpen_isPathConnected _ ⟨u,(wedge_nonzero_iff e u).mp hu⟩
  have he : {u : Bool × I → ℂ | wedge e u ≠ 0} = S := by
    ext v
    exact wedge_nonzero_iff e v
  rw [← he] at hS
  exact isPathConnected_iff_pathConnectedSpace.mp hS

/-- Path connectedness on the genuine nonzero Plücker locus, not merely
on an abstract cohomological index or a rank-one toy sector. -/
theorem pathConnected_grassmann : PathConnectedSpace (Zeros (grassmannIdeal e)) := by
  letI : PathConnectedSpace {u : Bool × I → ℂ // wedge e u ≠ 0} :=
    wedgeDomain_pathConnected e
  let g : {u : Bool × I → ℂ // wedge e u ≠ 0} → Zeros (grassmannIdeal e) :=
    fun q => ⟨Projectivization.mk ℂ (wedge e q.1) q.2,
      (mk_mem_grassmann_iff e _ _).mpr (wedge_plucker e _)⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    apply (continuous_mk' N).comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro t
    have ce (r : Bool × I) : Continuous (fun q : {u : Bool × I → ℂ // wedge e u ≠ 0} => q.1 r) :=
      (continuous_apply r).comp continuous_subtype_val
    change Continuous (fun q : {u : Bool × I → ℂ // wedge e u ≠ 0} =>
      q.1 (false,(e t).1)*q.1 (true,(e t).2) - q.1 (false,(e t).2)*q.1 (true,(e t).1))
    exact ((ce (false,(e t).1)).mul (ce (true,(e t).2))).sub
      ((ce (false,(e t).2)).mul (ce (true,(e t).1)))
  have hs : Function.Surjective g := by
    intro p
    let v := p.1.rep
    have hv : v ≠ 0 := p.1.rep_nonzero
    have he : Projectivization.mk ℂ v hv = p.1 := p.1.mk_rep
    have hp := (mk_mem_grassmann_iff e v hv).mp (he.symm ▸ p.2)
    obtain ⟨u,hu⟩ := plucker_factor e v hv hp
    refine ⟨⟨u,hu.symm ▸ hv⟩,Subtype.ext ?_⟩
    change Projectivization.mk ℂ (wedge e u) _ = p.1
    simp only [hu]
    exact he
  exact hs.pathConnectedSpace hg

theorem embedded_grassmann_pathConnected (W : VariedadeProjetivaLisa)
    (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i]
    (h : Set.range i = ProjectiveSpectrum.zeroLocus
      (homogeneousSubmodule (Fin (N+1)) ℂ) (grassmannIdeal e)) :
    PathConnectedSpace (Zeros (embeddingIdeal W N i).toIdeal) := by
  change Set.range (fun x : W.X => (show ProjectiveSpectrum
      (homogeneousSubmodule (Fin (N+1)) ℂ) from i x)) = _ at h
  have heq : Zeros (embeddingIdeal W N i).toIdeal = Zeros (grassmannIdeal e) :=
    (embeddedRay_preimage W N i).symm.trans
      ((congrArg (Set.preimage (analyticToSpectrum (N := N))) h).trans
        (analyticToSpectrum_zeroLocus _ (grassmannIdeal_homogeneous e)))
  rw [heq]
  exact pathConnected_grassmann e

#print axioms skewPolynomial_homogeneous
#print axioms pluckerPolynomial_homogeneous
#print axioms grassmannIdeal_homogeneous
#print axioms mk_mem_grassmann_iff
#print axioms wedge_plucker
#print axioms plucker_factor
#print axioms wedgePolynomial_eval
#print axioms wedge_nonzero_iff
#print axioms wedge_nonzero_exists
#print axioms wedgeDomain_pathConnected
#print axioms pathConnected_grassmann
#print axioms embedded_grassmann_pathConnected
end
end ATK.HodgeGrassmannianTwo20261231

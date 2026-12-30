import ATK.HodgeProjectiveCharts20261230
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Algebra MvPolynomial Topology
open ATK.HodgeProjectiveCharts20261230
open scoped BigOperators Matrix
namespace ATK.HodgeSubmersiveAnalytic20261230

variable {S ι σ : Type*} [CommRing S] [Algebra ℂ S] [Fintype ι] [Fintype σ]
variable (P : SubmersivePresentation ℂ S ι σ)

/-- The genuine coordinates of a complex point of a presented algebra. -/
def pointCoordinates (e : S →ₐ[ℂ] ℂ) : ι → ℂ := fun i => e (P.val i)

def presentationResidual (z : ι → ℂ) : σ → ℂ :=
  fun j => eval z (P.relation j)

theorem presentationResidual_zero (e : S →ₐ[ℂ] ℂ) :
    presentationResidual P (pointCoordinates P e) = 0 := by
  funext j
  have he := congrArg e (P.toPreSubmersivePresentation.toPresentation.aeval_val_relation j)
  rw [comp_aeval_apply] at he
  change eval (fun i => e (P.val i)) (P.relation j) = 0
  simpa only [aeval_eq_eval,map_zero] using he

noncomputable def presentationDerivative (z : ι → ℂ) : (ι → ℂ) →L[ℂ] (σ → ℂ) :=
  ContinuousLinearMap.pi (fun j => polynomialJacobianRow (P.relation j) z)

theorem presentation_hasFDerivAt (z : ι → ℂ) :
    HasFDerivAt (presentationResidual P) (presentationDerivative P z) z :=
  hasFDerivAt_pi.mpr (fun j => hasFDerivAt_mvEval (P.relation j) z)

theorem presentation_contDiff {n : WithTop ℕ∞} :
    ContDiff ℂ n (presentationResidual P) :=
  contDiff_pi.mpr (fun j => contDiff_mvEval (P.relation j))

theorem presentation_hasStrictFDerivAt (z : ι → ℂ) :
    HasStrictFDerivAt (presentationResidual P) (presentationDerivative P z) z :=
  ((presentation_contDiff P (n := 1)).contDiffAt).hasStrictFDerivAt'
    (presentation_hasFDerivAt P z) one_ne_zero

/-- The independent-variable block of the true derivative, with rows indexed
by the defining relations (transpose of the algebraic presentation convention). -/
noncomputable def presentationSelectedMatrix (z : ι → ℂ) : Matrix σ σ ℂ :=
  fun j i => eval z (pderiv (P.map i) (P.relation j))

theorem presentationSelectedMatrix_isUnit_det [DecidableEq σ] (e : S →ₐ[ℂ] ℂ) :
    IsUnit (presentationSelectedMatrix P (pointCoordinates P e)).det := by
  classical
  let Q := P.toPreSubmersivePresentation
  have hu : IsUnit (e Q.jacobian) := P.jacobian_isUnit.map e
  rw [Q.jacobian_eq_jacobiMatrix_det, Q.algebraMap_eq] at hu
  change IsUnit (e (aeval Q.val Q.jacobiMatrix.det)) at hu
  rw [comp_aeval_apply] at hu
  change IsUnit (eval (pointCoordinates P e) Q.jacobiMatrix.det) at hu
  rw [RingHom.map_det] at hu
  have hm : (eval (pointCoordinates P e)).mapMatrix Q.jacobiMatrix =
      (presentationSelectedMatrix P (pointCoordinates P e))ᵀ := by
    ext i j
    change eval (pointCoordinates P e) (Q.jacobiMatrix i j) = _
    rw [Q.jacobiMatrix_apply]
    rfl
  rw [hm, Matrix.det_transpose] at hu
  exact hu

/-- Lift a variation of the selected coordinates to all variables,
using the original presentation's injective relation-to-variable map. -/
noncomputable def extendSelected (u : σ → ℂ) : ι → ℂ := by
  classical
  exact fun i => ∑ j, if P.map j = i then u j else 0

theorem extendSelected_apply (u : σ → ℂ) (j : σ) :
    extendSelected P u (P.map j) = u j := by
  classical
  unfold extendSelected
  simp [P.map_inj.eq_iff, Finset.sum_ite_eq']

theorem presentationDerivative_extendSelected (z : ι → ℂ) (u : σ → ℂ) :
    presentationDerivative P z (extendSelected P u) = presentationSelectedMatrix P z *ᵥ u := by
  classical
  funext j
  change polynomialJacobianRow (P.relation j) z (extendSelected P u) = _
  rw [polynomialJacobianRow_apply]
  unfold extendSelected presentationSelectedMatrix
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (P.map k)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- The complex derivative is onto at every genuine complex point of the
submersive presentation. This is an actual rank producer, not an assumed
Jacobian condition on a redundant generating family. -/
theorem presentationDerivative_surjective (e : S →ₐ[ℂ] ℂ) :
    Function.Surjective (presentationDerivative P (pointCoordinates P e)) := by
  classical
  let A := presentationSelectedMatrix P (pointCoordinates P e)
  let E := A.toLinearEquiv (Pi.basisFun ℂ σ) (presentationSelectedMatrix_isUnit_det P e)
  intro y
  obtain ⟨u,hu⟩ := E.surjective y
  refine ⟨extendSelected P u,?_⟩
  rw [presentationDerivative_extendSelected]
  change A *ᵥ u = y
  simpa [E, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply] using hu

theorem presentationDerivative_range_top (e : S →ₐ[ℂ] ℂ) :
    (presentationDerivative P (pointCoordinates P e)).range = ⊤ :=
  LinearMap.range_eq_top.mpr (presentationDerivative_surjective P e)

/-- The native inverse-function theorem applied at a genuine complex point
of a standard smooth presentation. Its target is the residual and the
kernel of its actual derivative. -/
noncomputable def localImplicitChart (e : S →ₐ[ℂ] ℂ) :
    OpenPartialHomeomorph (ι → ℂ)
      ((σ → ℂ) × (presentationDerivative P (pointCoordinates P e)).ker) :=
  (presentation_hasStrictFDerivAt P (pointCoordinates P e)).implicitToOpenPartialHomeomorph
    (presentationResidual P) (presentationDerivative P (pointCoordinates P e))
    (presentationDerivative_range_top P e)

theorem localImplicitChart_fst (e : S →ₐ[ℂ] ℂ) (z : ι → ℂ) :
    (localImplicitChart P e z).1 = presentationResidual P z := by
  exact (presentation_hasStrictFDerivAt P (pointCoordinates P e)).implicitToOpenPartialHomeomorph_fst
    (presentationDerivative_range_top P e) z

theorem localImplicitChart_mem_source (e : S →ₐ[ℂ] ℂ) :
    pointCoordinates P e ∈ (localImplicitChart P e).source :=
  (presentation_hasStrictFDerivAt P (pointCoordinates P e)).mem_implicitToOpenPartialHomeomorph_source
    (presentationDerivative_range_top P e)

theorem localImplicitChart_at_point (e : S →ₐ[ℂ] ℂ) :
    localImplicitChart P e (pointCoordinates P e) = (0,0) := by
  rw [localImplicitChart, HasStrictFDerivAt.implicitToOpenPartialHomeomorph_self,
    presentationResidual_zero]

/-- The true tangent-space dimension equals the algebraic presentation dimension. -/
theorem presentationDerivative_kernel_finrank (e : S →ₐ[ℂ] ℂ) :
    Module.finrank ℂ (presentationDerivative P (pointCoordinates P e)).ker =
      P.toPreSubmersivePresentation.toPresentation.dimension := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (presentationDerivative P (pointCoordinates P e)).toLinearMap
  change Module.finrank ℂ (presentationDerivative P (pointCoordinates P e)).range +
    Module.finrank ℂ (presentationDerivative P (pointCoordinates P e)).ker =
    Module.finrank ℂ (ι → ℂ) at h
  rw [presentationDerivative_range_top, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h
  unfold Algebra.Presentation.dimension
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

#print axioms presentationDerivative_kernel_finrank

/-- A residual zero determines a genuine complex-valued algebra map because
the prescribed polynomial relations generate the entire kernel. -/
theorem presentation_residual_ker_le (z : ι → ℂ) (hz : presentationResidual P z = 0) :
    RingHom.ker (aeval P.val : MvPolynomial ι ℂ →ₐ[ℂ] S).toRingHom ≤
      RingHom.ker (aeval z : MvPolynomial ι ℂ →ₐ[ℂ] ℂ).toRingHom := by
  let Q := P.toPreSubmersivePresentation.toPresentation
  have hker : RingHom.ker (aeval P.val : MvPolynomial ι ℂ →ₐ[ℂ] S).toRingHom = Q.ker :=
    Q.ker_eq_ker_aeval_val.symm
  rw [hker, ← Q.span_range_relation_eq_ker, Ideal.span_le]
  rintro f ⟨j,rfl⟩
  change eval z (P.relation j) = 0
  exact congrFun hz j

noncomputable def pointOfResidualZero (z : ι → ℂ) (hz : presentationResidual P z = 0) :
    S →ₐ[ℂ] ℂ :=
  AlgHom.liftOfSurjective (aeval P.val)
    P.toPreSubmersivePresentation.toPresentation.toGenerators.aeval_val_surjective
    (aeval z) (presentation_residual_ker_le P z hz)

theorem pointOfResidualZero_coordinates (z : ι → ℂ) (hz : presentationResidual P z = 0) :
    pointCoordinates P (pointOfResidualZero P z hz) = z := by
  funext i
  change pointOfResidualZero P z hz (P.val i) = z i
  have hX : (aeval P.val : MvPolynomial ι ℂ →ₐ[ℂ] S) (X i) = P.val i :=
    aeval_X (f := P.val) i
  rw [← hX]
  unfold pointOfResidualZero
  rw [AlgHom.liftOfSurjective_apply, aeval_X]

theorem pointCoordinates_injective :
    Function.Injective (pointCoordinates P) := by
  intro e e' h
  ext s
  obtain ⟨f,rfl⟩ := P.toPreSubmersivePresentation.toPresentation.toGenerators.aeval_val_surjective s
  rw [comp_aeval_apply, comp_aeval_apply]
  change aeval (pointCoordinates P e) f = aeval (pointCoordinates P e') f
  rw [h]

noncomputable def presentationComplexPointsEquiv :
    (S →ₐ[ℂ] ℂ) ≃ {z : ι → ℂ // presentationResidual P z = 0} :=
  Equiv.ofBijective (fun e => ⟨pointCoordinates P e,presentationResidual_zero P e⟩)
    ⟨fun _ _ h => pointCoordinates_injective P (congrArg Subtype.val h),
     fun z => ⟨pointOfResidualZero P z.1 z.2,Subtype.ext (pointOfResidualZero_coordinates P z.1 z.2)⟩⟩

#print axioms presentation_residual_ker_le
#print axioms pointOfResidualZero
#print axioms pointOfResidualZero_coordinates
#print axioms pointCoordinates_injective
#print axioms presentationComplexPointsEquiv

section GenuineScheme

open AlgebraicGeometry CategoryTheory
open ATK.HodgeOficial ATK.HodgeProjectiveRay20261230

/-- The actual local scalar map from ℂ to the ring of sections on an open
of the original scheme. -/
theorem localBaseLE (W : VariedadeProjetivaLisa) (U : W.X.Opens) :
    U ≤ W.estrutura ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of ℂ)).Opens) := by simp

noncomputable def localBaseMap (W : VariedadeProjetivaLisa) (U : W.X.Opens) :
    ℂ →+* Γ(W.X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
    W.estrutura.appLE ⊤ U (localBaseLE W U)).hom

/-- The native smoothness of W supplies an affine neighborhood that is
standard smooth over ℂ, with the original relative dimension W.n. -/
theorem scheme_localStandardSmooth (W : VariedadeProjetivaLisa) (x : W.X) :
    ∃ (U : W.X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U),
      (localBaseMap W U).IsStandardSmoothOfRelativeDimension W.n := by
  letI : SmoothOfRelativeDimension W.n W.estrutura := W.lisa
  obtain ⟨B,hB,U,hU,hx,e,hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := W.n) (f := W.estrutura) x
  have hBtop : B = ⊤ := by
    ext y
    have hy : y = W.estrutura x := Subsingleton.elim _ _
    have hmem : W.estrutura x ∈ B := e hx
    simp [hy,hmem]
  subst B
  refine ⟨U,hU,hx,?_⟩
  have h0 := RingHom.IsStandardSmoothOfRelativeDimension.equiv
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
  have hh := hs.comp h0
  rw [Nat.add_zero] at hh
  exact hh

/-- The original complex point gives evaluation on any affine neighborhood,
without selecting an unrelated algebraic model. -/
noncomputable def localPointMorphism (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) : Spec (CommRingCat.of ℂ) ⟶ W.X :=
  (projectiveAnalytification_equivComplexPoints W p).1

theorem localPointMorphism_comp (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) :
    localPointMorphism W p ≫ W.estrutura = 𝟙 _ :=
  (projectiveAnalytification_equivComplexPoints W p).2

theorem localPointMorphism_mem (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) (U : W.X.Opens)
    (hp : projectiveAnalytification_toScheme W p ∈ U) :
    ⊤ ≤ (localPointMorphism W p) ⁻¹ᵁ U := by
  intro y _
  change localPointMorphism W p y ∈ U
  have hy : y = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  rw [hy]
  exact projectiveAnalytification_complexPoint_eval W p ▸ hp

noncomputable def localPointRingHom (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) (U : W.X.Opens)
    (hp : projectiveAnalytification_toScheme W p ∈ U) :
    Γ(W.X,U) →+* ℂ :=
  ((localPointMorphism W p).appLE U ⊤ (localPointMorphism_mem W p U hp) ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom

theorem localPointRingHom_comp (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) (U : W.X.Opens)
    (hp : projectiveAnalytification_toScheme W p ∈ U) :
    (localPointRingHom W p U hp).comp (localBaseMap W U) = RingHom.id ℂ := by
  have hc : W.estrutura.appLE ⊤ U (localBaseLE W U) ≫
      (localPointMorphism W p).appLE U ⊤ (localPointMorphism_mem W p U hp) = 𝟙 _ := by
    calc
      _ = (localPointMorphism W p ≫ W.estrutura).appTop := by
        exact Scheme.Hom.appLE_comp_appLE (localPointMorphism W p) W.estrutura
          ⊤ U ⊤ (localBaseLE W U) (localPointMorphism_mem W p U hp)
      _ = _ := by rw [localPointMorphism_comp]; rfl
  have hh : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      W.estrutura.appLE ⊤ U (localBaseLE W U) ≫
      (localPointMorphism W p).appLE U ⊤ (localPointMorphism_mem W p U hp) ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = 𝟙 _ := by
    rw [← Category.assoc (W.estrutura.appLE ⊤ U (localBaseLE W U)), hc]
    simp
  exact congrArg CommRingCat.Hom.hom hh

/-- Actual complex evaluation as an algebra homomorphism on the local ring
of functions with its prescribed structural algebra. -/
noncomputable def localPointAlgHom (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) (U : W.X.Opens)
    (hp : projectiveAnalytification_toScheme W p ∈ U) :
    @AlgHom ℂ Γ(W.X,U) ℂ _ _ _ (localBaseMap W U).toAlgebra _ := by
  letI := (localBaseMap W U).toAlgebra
  refine { toRingHom := localPointRingHom W p U hp, commutes' := ?_ }
  intro r
  exact DFunLike.congr_fun (localPointRingHom_comp W p U hp) r

/-- All inputs of the implicit-function producer extracted from a genuine
projective complex point and the scheme's native smoothness field. -/
structure LocalPresentationAt (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) where
  U : W.X.Opens
  affine : IsAffineOpen U
  mem : projectiveAnalytification_toScheme W p ∈ U
  vars : Type
  rels : Type
  varsFintype : Fintype vars
  relsFintype : Fintype rels
  presentation : by
    letI := relsFintype
    letI := (localBaseMap W U).toAlgebra
    exact SubmersivePresentation ℂ Γ(W.X,U) vars rels
  dimension_eq : by
    letI := relsFintype
    letI := (localBaseMap W U).toAlgebra
    exact presentation.toPreSubmersivePresentation.toPresentation.dimension = W.n

theorem localPresentationAt_nonempty (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) : Nonempty (LocalPresentationAt W p) := by
  obtain ⟨U,hU,hp,hstd⟩ := scheme_localStandardSmooth W (projectiveAnalytification_toScheme W p)
  letI := (localBaseMap W U).toAlgebra
  letI : Algebra.IsStandardSmoothOfRelativeDimension W.n ℂ Γ(W.X,U) := hstd
  obtain ⟨ι,σ,hσ,hι,P,hP⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := W.n) (R := ℂ) (S := Γ(W.X,U))
  letI := hσ
  letI := hι
  exact ⟨⟨U,hU,hp,ι,σ,Fintype.ofFinite ι,Fintype.ofFinite σ,P,hP⟩⟩

noncomputable def localPresentationAt (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) : LocalPresentationAt W p :=
  Classical.choice (localPresentationAt_nonempty W p)

noncomputable def LocalPresentationAt.implicitChart {W : VariedadeProjetivaLisa}
    {p : projectiveAnalytification W} (L : LocalPresentationAt W p) :
    letI := L.varsFintype
    letI := L.relsFintype
    letI := (localBaseMap W L.U).toAlgebra
    OpenPartialHomeomorph (L.vars → ℂ) ((L.rels → ℂ) ×
      (presentationDerivative L.presentation
        (pointCoordinates L.presentation (localPointAlgHom W p L.U L.mem))).ker) := by
  letI := L.varsFintype
  letI := L.relsFintype
  letI := (localBaseMap W L.U).toAlgebra
  exact localImplicitChart L.presentation (localPointAlgHom W p L.U L.mem)

/-- For every actual analytic point, the inverse-function producer on its
standard smooth affine presentation has tangent rank W.n. -/
theorem LocalPresentationAt.tangentRank {W : VariedadeProjetivaLisa}
    {p : projectiveAnalytification W} (L : LocalPresentationAt W p) :
    letI := L.varsFintype
    letI := L.relsFintype
    letI := (localBaseMap W L.U).toAlgebra
    Module.finrank ℂ (presentationDerivative L.presentation
      (pointCoordinates L.presentation (localPointAlgHom W p L.U L.mem))).ker = W.n := by
  letI := L.varsFintype
  letI := L.relsFintype
  letI := (localBaseMap W L.U).toAlgebra
  exact (presentationDerivative_kernel_finrank L.presentation
    (localPointAlgHom W p L.U L.mem)).trans L.dimension_eq

#print axioms localPresentationAt_nonempty
#print axioms localPresentationAt
#print axioms LocalPresentationAt.implicitChart
#print axioms LocalPresentationAt.tangentRank

end GenuineScheme

#print axioms localBaseLE
#print axioms localBaseMap
#print axioms scheme_localStandardSmooth
#print axioms localPointMorphism
#print axioms localPointMorphism_comp
#print axioms localPointMorphism_mem
#print axioms localPointRingHom
#print axioms localPointRingHom_comp
#print axioms localPointAlgHom
#print axioms pointCoordinates
#print axioms presentationResidual
#print axioms presentationResidual_zero
#print axioms presentationDerivative
#print axioms presentation_hasFDerivAt
#print axioms presentation_contDiff
#print axioms presentation_hasStrictFDerivAt
#print axioms presentationSelectedMatrix
#print axioms presentationSelectedMatrix_isUnit_det
#print axioms extendSelected
#print axioms extendSelected_apply
#print axioms presentationDerivative_extendSelected
#print axioms presentationDerivative_surjective
#print axioms presentationDerivative_range_top
#print axioms localImplicitChart
#print axioms localImplicitChart_fst
#print axioms localImplicitChart_mem_source
#print axioms localImplicitChart_at_point

end ATK.HodgeSubmersiveAnalytic20261230
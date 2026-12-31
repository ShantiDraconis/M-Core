import ATK.HodgeProjectiveRay20261230
import Mathlib.Topology.Constructions
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.MvPolynomial.PDeriv

open MvPolynomial Topology AlgebraicGeometry
open ATK.HodgeAnalitico ATK.HodgeOficial ATK.HodgeProjectiveRay20261230
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ATK.HodgeProjectiveCharts20261230

def chartDomain {N : ℕ} (k : Fin (N+1)) : Set (PN N) := {p | p.rep k ≠ 0}

theorem mk_mem_chartDomain {N : ℕ} (k : Fin (N+1)) (v : V N) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ chartDomain k ↔ v k ≠ 0 := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change (Projectivization.mk ℂ v hv).rep k ≠ 0 ↔ _
  rw [← ha]
  change (a : ℂ) * v k ≠ 0 ↔ _
  simp [a.ne_zero]

theorem isOpen_chartDomain {N : ℕ} (k : Fin (N+1)) : IsOpen (chartDomain k) := by
  rw [← (isQuotientMap_mk' N).isOpen_preimage]
  have h : (Projectivization.mk' ℂ : {v : V N // v ≠ 0} → PN N) ⁻¹' chartDomain k =
      {v : {v : V N // v ≠ 0} | v.1 k ≠ 0} := by
    ext ⟨v,hv⟩
    exact mk_mem_chartDomain k v hv
  rw [h]
  exact isOpen_ne.preimage ((continuous_apply k).comp continuous_subtype_val)

theorem chartDomain_cover {N : ℕ} (p : PN N) :
    ∃ k : Fin (N+1), p ∈ chartDomain k := by
  by_contra! h
  apply p.rep_nonzero
  funext k
  exact not_not.mp (h k)

def affineHyperplane {N : ℕ} (k : Fin (N+1)) : Set (V N) := {v | v k = 1}

noncomputable def chartForward {N : ℕ} (k : Fin (N+1)) :
    chartDomain k → affineHyperplane k := fun p =>
  ⟨fun i => p.1.rep i / p.1.rep k, div_self p.2⟩

theorem chartForward_mk {N : ℕ} (k : Fin (N+1)) (v : V N) (hv : v ≠ 0) (hk : v k ≠ 0) :
    (chartForward k ⟨Projectivization.mk ℂ v hv,(mk_mem_chartDomain k v hv).mpr hk⟩).1 =
      fun i => v i / v k := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  funext i
  change (Projectivization.mk ℂ v hv).rep i / (Projectivization.mk ℂ v hv).rep k = _
  rw [← ha]
  change (a : ℂ) * v i / ((a : ℂ) * v k) = _
  field_simp [a.ne_zero,hk]

noncomputable def chartBackward {N : ℕ} (k : Fin (N+1)) :
    affineHyperplane k → chartDomain k := fun v => by
  have hk : (v.1 k : ℂ) ≠ 0 := by rw [v.2]; exact one_ne_zero
  have hv : v.1 ≠ 0 := fun h => hk (congrFun h k)
  exact ⟨Projectivization.mk ℂ v.1 hv,(mk_mem_chartDomain k v.1 hv).mpr hk⟩

theorem chartForward_backward {N : ℕ} (k : Fin (N+1)) (v : affineHyperplane k) :
    chartForward k (chartBackward k v) = v := by
  apply Subtype.ext
  have hk : (v.1 k : ℂ) ≠ 0 := by rw [v.2]; exact one_ne_zero
  have hv : v.1 ≠ 0 := fun h => hk (congrFun h k)
  change (chartForward k ⟨Projectivization.mk ℂ v.1 hv,(mk_mem_chartDomain k v.1 hv).mpr hk⟩).1 = _
  rw [chartForward_mk k v.1 hv hk]
  funext i
  change v.1 i / v.1 k = v.1 i
  rw [show v.1 k = 1 from v.2, div_one]

theorem chartBackward_forward {N : ℕ} (k : Fin (N+1)) (p : chartDomain k) :
    chartBackward k (chartForward k p) = p := by
  apply Subtype.ext
  change Projectivization.mk ℂ (chartForward k p).1 _ = p.1
  rw [← p.1.mk_rep, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (p.1.rep k)⁻¹ (inv_ne_zero p.2), ?_⟩
  funext i
  change (p.1.rep k)⁻¹ * p.1.rep i = p.1.rep i / p.1.rep k
  rw [div_eq_mul_inv, mul_comm]

theorem continuous_chartForward {N : ℕ} (k : Fin (N+1)) :
    Continuous (chartForward k) := by
  rw [((isQuotientMap_mk' N).restrictPreimage_isOpen (isOpen_chartDomain k)).continuous_iff]
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have heq : (fun x : {v : {v : V N // v ≠ 0} //
      Projectivization.mk' ℂ v ∈ chartDomain k} =>
        (chartForward k ⟨Projectivization.mk' ℂ x.1,x.2⟩).1 i) =
      fun x => x.1.1 i / x.1.1 k := by
    funext x
    exact congrFun (chartForward_mk k x.1.1 x.1.2 ((mk_mem_chartDomain k _ _).mp x.2)) i
  change Continuous (fun x : {v : {v : V N // v ≠ 0} //
      Projectivization.mk' ℂ v ∈ chartDomain k} =>
        (chartForward k ⟨Projectivization.mk' ℂ x.1,x.2⟩).1 i)
  rw [heq]
  exact (((continuous_apply i).comp continuous_subtype_val).comp continuous_subtype_val).div
    (((continuous_apply k).comp continuous_subtype_val).comp continuous_subtype_val)
    (fun x => (mk_mem_chartDomain k _ _).mp x.2)

theorem continuous_chartBackward {N : ℕ} (k : Fin (N+1)) :
    Continuous (chartBackward k) := by
  apply Continuous.subtype_mk
  apply (continuous_mk' N).comp
  exact continuous_subtype_val.subtype_mk _

noncomputable def chartHomeomorph {N : ℕ} (k : Fin (N+1)) :
    chartDomain k ≃ₜ affineHyperplane k where
  toFun := chartForward k
  invFun := chartBackward k
  left_inv := chartBackward_forward k
  right_inv := chartForward_backward k
  continuous_toFun := continuous_chartForward k
  continuous_invFun := continuous_chartBackward k

theorem chartForward_eval_zero_iff {N : ℕ} (k : Fin (N+1)) (p : chartDomain k)
    (f : P N) (d : ℕ) (hf : f.IsHomogeneous d) :
    eval (chartForward k p).1 f = 0 ↔ eval p.1.rep f = 0 := by
  have he : (chartForward k p).1 = (p.1.rep k)⁻¹ • p.1.rep := by
    funext i
    change p.1.rep i / p.1.rep k = (p.1.rep k)⁻¹ * p.1.rep i
    rw [div_eq_mul_inv,mul_comm]
  rw [he]
  exact eval_smul_eq_zero_iff hf (inv_ne_zero p.2) _

noncomputable def zeroChartHomeomorph {N : ℕ} (k : Fin (N+1)) (I : Ideal (P N)) :
    {p : chartDomain k // p.1 ∈ Zeros I} ≃ₜ
      {v : affineHyperplane k // ∀ f ∈ I, ∀ d, f.IsHomogeneous d → eval v.1 f = 0} :=
  (chartHomeomorph k).subtype (fun p => by
    change (∀ f ∈ I, ∀ d, f.IsHomogeneous d → eval p.1.rep f = 0) ↔
      (∀ f ∈ I, ∀ d, f.IsHomogeneous d → eval (chartForward k p).1 f = 0)
    exact forall₂_congr (fun f _ => forall₂_congr (fun d hf => (chartForward_eval_zero_iff k p f d hf).symm)))

/-- Deleting the fixed coordinate gives affine complex coordinates. -/
abbrev ChartIndices {N : ℕ} (k : Fin (N+1)) := {j : Fin (N+1) // j ≠ k}

def insertOne {N : ℕ} (k : Fin (N+1)) (z : ChartIndices k → ℂ) : V N :=
  fun j => if h : j ≠ k then z ⟨j,h⟩ else 1

theorem insertOne_mem {N : ℕ} (k : Fin (N+1)) (z : ChartIndices k → ℂ) :
    insertOne k z ∈ affineHyperplane k := by
  change insertOne k z k = 1
  simp [insertOne]

theorem continuous_insertOne {N : ℕ} (k : Fin (N+1)) :
    Continuous (insertOne k) := by
  apply continuous_pi
  intro j
  by_cases h : j = k
  · simp [insertOne,h,continuous_const]
  · simpa [insertOne,h] using (continuous_apply (⟨j,h⟩ : ChartIndices k))

noncomputable def hyperplaneCoordinates {N : ℕ} (k : Fin (N+1)) :
    affineHyperplane k ≃ₜ (ChartIndices k → ℂ) where
  toFun v j := v.1 j.1
  invFun z := ⟨insertOne k z,insertOne_mem k z⟩
  left_inv := by
    intro v
    apply Subtype.ext
    funext j
    by_cases h : j = k
    · subst j
      change insertOne k (fun j => v.1 j.1) k = v.1 k
      rw [show v.1 k = 1 from v.2]
      simp [insertOne]
    · simp [insertOne,h]
  right_inv := by
    intro z
    funext j
    simp [insertOne,j.2]
  continuous_toFun := continuous_pi (fun j => (continuous_apply j.1).comp continuous_subtype_val)
  continuous_invFun := (continuous_insertOne k).subtype_mk _

/-- The real projective atlas charts are homeomorphic to an affine complex
coordinate space indexed by all but one of the original coordinates. -/
noncomputable def affineChart {N : ℕ} (k : Fin (N+1)) :
    chartDomain k ≃ₜ (ChartIndices k → ℂ) :=
  (chartHomeomorph k).trans (hyperplaneCoordinates k)

theorem chartTransition {N : ℕ} (k j : Fin (N+1)) (p : chartDomain k)
    (hj : p.1 ∈ chartDomain j) :
    (chartForward j ⟨p.1,hj⟩).1 = fun i =>
      (chartForward k p).1 i / (chartForward k p).1 j := by
  funext i
  change p.1.rep i / p.1.rep j =
    (p.1.rep i / p.1.rep k) / (p.1.rep j / p.1.rep k)
  have hk : p.1.rep k ≠ 0 := p.2
  have hj' : p.1.rep j ≠ 0 := hj
  field_simp [hk,hj']

noncomputable def dehomogenize {N : ℕ} (k : Fin (N+1)) :
    P N →+* MvPolynomial (ChartIndices k) ℂ :=
  eval₂Hom C (fun j => if h : j ≠ k then X ⟨j,h⟩ else 1)

theorem dehomogenize_eval {N : ℕ} (k : Fin (N+1)) (z : ChartIndices k → ℂ) (f : P N) :
    eval z (dehomogenize k f) = eval (insertOne k z) f := by
  unfold dehomogenize
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 1
  ext a
  · simp
  · rw [eval₂Hom_X', eval_X]
    by_cases h : a = k <;> simp [insertOne,h]

theorem affineChart_eval_zero_iff {N : ℕ} (k : Fin (N+1)) (p : chartDomain k)
    (f : P N) (d : ℕ) (hf : f.IsHomogeneous d) :
    eval (affineChart k p) (dehomogenize k f) = 0 ↔ eval p.1.rep f = 0 := by
  rw [dehomogenize_eval]
  have he : insertOne k (affineChart k p) = (chartForward k p).1 :=
    congrArg Subtype.val ((hyperplaneCoordinates k).symm_apply_apply (chartForward k p))
  rw [he]
  exact chartForward_eval_zero_iff k p f d hf

/-- Explicit affine polynomial chart on any projective homogeneous zero locus. -/
noncomputable def affineZeroChart {N : ℕ} (k : Fin (N+1)) (I : Ideal (P N)) :
    {p : chartDomain k // p.1 ∈ Zeros I} ≃ₜ
      {z : ChartIndices k → ℂ // ∀ f ∈ I, ∀ d, f.IsHomogeneous d →
        eval z (dehomogenize k f) = 0} :=
  (affineChart k).subtype (fun p => by
    change (∀ f ∈ I, ∀ d, f.IsHomogeneous d → eval p.1.rep f = 0) ↔
      (∀ f ∈ I, ∀ d, f.IsHomogeneous d → eval (affineChart k p) (dehomogenize k f) = 0)
    exact forall₂_congr (fun f _ => forall₂_congr (fun d hf => (affineChart_eval_zero_iff k p f d hf).symm)))

theorem homogeneousEval_iff_all {N : ℕ} (I : Ideal (P N))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (N+1)) ℂ)) (v : V N) :
    (∀ f ∈ I, ∀ d, f.IsHomogeneous d → eval v f = 0) ↔
      (∀ f ∈ I, eval v f = 0) := by
  constructor
  · intro h f hf
    rw [← sum_homogeneousComponent f, map_sum]
    exact Finset.sum_eq_zero (fun d _ => h _ (homogeneousComponent_mem_of_mem hI hf d) d
      (homogeneousComponent_isHomogeneous d f))
  · intro h f hf _ _
    exact h f hf

/-- Finite generators are extracted from the actual homogeneous ideal, not
supplied as a separate analytic model. -/
noncomputable def finiteGenerators {N : ℕ} (I : Ideal (P N)) : Finset (P N) :=
  (IsNoetherian.noetherian I).choose

theorem finiteGenerators_span {N : ℕ} (I : Ideal (P N)) :
    Ideal.span (↑(finiteGenerators I) : Set (P N)) = I :=
  (IsNoetherian.noetherian I).choose_spec

theorem finiteGeneratorEval_iff {N : ℕ} (I : Ideal (P N)) (v : V N) :
    (∀ f ∈ I, eval v f = 0) ↔ (∀ f ∈ finiteGenerators I, eval v f = 0) := by
  constructor
  · intro h f hf
    exact h _ ((finiteGenerators_span I) ▸ Ideal.subset_span (show f ∈ (↑(finiteGenerators I) : Set (P N)) from hf))
  · intro h
    have hi : I ≤ RingHom.ker (eval v) := by
      rw [← finiteGenerators_span I, Ideal.span_le]
      intro f hf
      exact RingHom.mem_ker.mpr (h f hf)
    exact fun f hf => RingHom.mem_ker.mp (hi hf)

/-- Each chart is exactly the zeros of a finite family of explicitly
dehomogenized complex polynomials. No infinite residual family is discarded. -/
noncomputable def finiteAffineZeroChart {N : ℕ} (k : Fin (N+1))
    (I : Ideal (P N)) (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (N+1)) ℂ)) :
    {p : chartDomain k // p.1 ∈ Zeros I} ≃ₜ
      {z : ChartIndices k → ℂ // ∀ f ∈ finiteGenerators I, eval z (dehomogenize k f) = 0} :=
  (affineChart k).subtype (fun p => by
    change (∀ f ∈ I, ∀ d, f.IsHomogeneous d → eval p.1.rep f = 0) ↔ _
    calc
      _ ↔ (∀ f ∈ I, ∀ d, f.IsHomogeneous d → eval (affineChart k p) (dehomogenize k f) = 0) :=
        forall₂_congr (fun f _ => forall₂_congr (fun d hf => (affineChart_eval_zero_iff k p f d hf).symm))
      _ ↔ (∀ f ∈ I, ∀ d, f.IsHomogeneous d → eval (insertOne k (affineChart k p)) f = 0) := by
        simp only [dehomogenize_eval]
      _ ↔ (∀ f ∈ I, eval (insertOne k (affineChart k p)) f = 0) :=
        homogeneousEval_iff_all I hI _
      _ ↔ _ := by simpa only [dehomogenize_eval] using
        finiteGeneratorEval_iff I (insertOne k (affineChart k p)))

/-- Swap the chart-domain restriction with the zero-locus restriction
without changing either topology. -/
def swapRestrictions {X : Type*} [TopologicalSpace X] (s t : Set X) :
    {x : s // x.1 ∈ t} ≃ₜ {x : t // x.1 ∈ s} where
  toFun x := ⟨⟨x.1.1,x.2⟩,x.1.2⟩
  invFun x := ⟨⟨x.1.1,x.2⟩,x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Actual analytic coordinate charts of the genuine C.an producer, with
finite affine equations extracted from W's own projective embedding. -/
noncomputable def projectiveFiniteChart (W : VariedadeProjetivaLisa)
    (k : Fin (chosenProjectiveN W + 1)) :
    {p : projectiveAnalytification W // p.1 ∈ chartDomain k} ≃ₜ
      {z : ChartIndices k → ℂ // ∀ f ∈ finiteGenerators
        (embeddingIdeal W (chosenProjectiveN W) (chosenProjectiveEmbedding W)).toIdeal,
          eval z (dehomogenize k f) = 0} := by
  let I := embeddingIdeal W (chosenProjectiveN W) (chosenProjectiveEmbedding W)
  exact (swapRestrictions (Zeros I.toIdeal) (chartDomain k)).trans
    (finiteAffineZeroChart k I.toIdeal I.isHomogeneous)

theorem projectiveFiniteChart_open (W : VariedadeProjetivaLisa)
    (k : Fin (chosenProjectiveN W + 1)) :
    IsOpen ({p : projectiveAnalytification W | p.1 ∈ chartDomain k}) :=
  (isOpen_chartDomain k).preimage continuous_subtype_val

theorem projectiveFiniteChart_cover (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) :
    ∃ k : Fin (chosenProjectiveN W + 1), p.1 ∈ chartDomain k :=
  chartDomain_cover p.1

/-- Multivariable polynomial evaluation is smooth at all orders, including for
the locally extracted finite equations. -/
theorem contDiff_mvEval {ι : Type*} [Fintype ι] {n : WithTop ℕ∞}
    (f : MvPolynomial ι ℂ) :
    ContDiff ℂ n (fun z : ι → ℂ => eval z f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℂ n (fun _ : ι → ℂ => a))
  | add f g hf hg => simpa only [map_add] using hf.add hg
  | mul_X f i hf => simpa only [map_mul, eval_X] using hf.mul (contDiff_apply ℂ (fun _ : ι => ℂ) i)

/-- Exact derivative row of the residual: the algebraic formal partials
are interpreted as the Fréchet derivative, not only a symbolic Jacobian. -/
noncomputable def polynomialJacobianRow {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℂ)
    (z : ι → ℂ) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ i, eval z (pderiv i f) • ContinuousLinearMap.proj i

theorem polynomialJacobianRow_apply {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℂ)
    (z w : ι → ℂ) :
    polynomialJacobianRow f z w = ∑ i, eval z (pderiv i f) * w i := by
  simp [polynomialJacobianRow,smul_eq_mul]

theorem hasFDerivAt_mvEval {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℂ) (z : ι → ℂ) :
    HasFDerivAt (fun x : ι → ℂ => eval x f) (polynomialJacobianRow f z) z := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    have he : polynomialJacobianRow (C a) z = 0 := by
      ext w
      simp [polynomialJacobianRow_apply]
    rw [he]
    simpa only [eval_C] using (hasFDerivAt_const a z)
  | add f g hf hg =>
    have he : polynomialJacobianRow (f+g) z = polynomialJacobianRow f z + polynomialJacobianRow g z := by
      ext w
      simp only [polynomialJacobianRow_apply,map_add, ContinuousLinearMap.add_apply, add_mul]
      rw [Finset.sum_add_distrib]
    rw [he]
    convert hf.add hg using 1 <;> ext x <;> simp
  | mul_X f j hf =>
    have hx : HasFDerivAt (fun x : ι → ℂ => x j) (ContinuousLinearMap.proj j) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).hasFDerivAt
    have he : polynomialJacobianRow (f * X j) z =
        eval z f • ContinuousLinearMap.proj j + z j • polynomialJacobianRow f z := by
      ext w
      simp only [polynomialJacobianRow_apply, pderiv_mul, map_add, map_mul, eval_X,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        ContinuousLinearMap.proj_apply, add_mul]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ i, eval z (pderiv i f) * z j * w i) =
          z j * ∑ i, eval z (pderiv i f) * w i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1,add_comm]
      simp only [pderiv_X, Pi.single_apply]
      simp [apply_ite, Finset.sum_ite_eq', mul_assoc]
    rw [he]
    convert hf.mul hx using 1 <;> ext x <;> simp

/-- The finite residual associated to the actual projective variety. -/
noncomputable def projectiveLocalResidual (W : VariedadeProjetivaLisa)
    (k : Fin (chosenProjectiveN W + 1)) (z : ChartIndices k → ℂ) :
    ↥(finiteGenerators (embeddingIdeal W _ (chosenProjectiveEmbedding W)).toIdeal) → ℂ :=
  fun f => eval z (dehomogenize k f.1)

theorem projectiveLocalResidual_contDiff (W : VariedadeProjetivaLisa)
    (k : Fin (chosenProjectiveN W + 1)) {n : WithTop ℕ∞} :
    ContDiff ℂ n (projectiveLocalResidual W k) :=
  contDiff_pi.mpr fun f => contDiff_mvEval (dehomogenize k f.1)

/-- Exact matrix of the finite local residual, built from its own polynomial
equations. The derivative includes every coordinate and generator. -/
noncomputable def projectiveLocalJacobian (W : VariedadeProjetivaLisa)
    (k : Fin (chosenProjectiveN W + 1)) (z : ChartIndices k → ℂ) :
    (ChartIndices k → ℂ) →L[ℂ]
      (↥(finiteGenerators (embeddingIdeal W _ (chosenProjectiveEmbedding W)).toIdeal) → ℂ) :=
  ContinuousLinearMap.pi (fun f => polynomialJacobianRow (dehomogenize k f.1) z)

theorem projectiveLocalResidual_hasFDerivAt (W : VariedadeProjetivaLisa)
    (k : Fin (chosenProjectiveN W + 1)) (z : ChartIndices k → ℂ) :
    HasFDerivAt (projectiveLocalResidual W k) (projectiveLocalJacobian W k z) z :=
  hasFDerivAt_pi.mpr (fun f => hasFDerivAt_mvEval (dehomogenize k f.1) z)

theorem projectiveLocalJacobian_apply (W : VariedadeProjetivaLisa)
    (k : Fin (chosenProjectiveN W + 1)) (z w : ChartIndices k → ℂ)
    (f : ↥(finiteGenerators (embeddingIdeal W _ (chosenProjectiveEmbedding W)).toIdeal)) :
    projectiveLocalJacobian W k z w f =
      ∑ i, eval z (pderiv i (dehomogenize k f.1)) * w i :=
  polynomialJacobianRow_apply _ _ _

theorem projectiveLocalResidual_zero_iff (W : VariedadeProjetivaLisa)
    (k : Fin (chosenProjectiveN W + 1)) (z : ChartIndices k → ℂ) :
    projectiveLocalResidual W k z = 0 ↔ ∀ f ∈ finiteGenerators
        (embeddingIdeal W _ (chosenProjectiveEmbedding W)).toIdeal,
        eval z (dehomogenize k f) = 0 := by
  constructor
  · intro h f hf
    exact congrFun h ⟨f,hf⟩
  · intro h
    funext f
    exact h f.1 f.2

/-- Direct original analytification chart with the local zero of the
finite residual vector as its target. -/
noncomputable def projectiveResidualChart (W : VariedadeProjetivaLisa)
    (k : Fin (chosenProjectiveN W + 1)) :
    {p : projectiveAnalytification W // p.1 ∈ chartDomain k} ≃ₜ
      {z : ChartIndices k → ℂ // projectiveLocalResidual W k z = 0} :=
  (projectiveFiniteChart W k).trans (Homeomorph.setCongr (by
    ext z
    exact (projectiveLocalResidual_zero_iff W k z).symm))

#print axioms projectiveLocalJacobian
#print axioms projectiveLocalResidual_hasFDerivAt
#print axioms projectiveLocalJacobian_apply
#print axioms projectiveLocalResidual_zero_iff
#print axioms projectiveResidualChart
#print axioms contDiff_mvEval
#print axioms polynomialJacobianRow
#print axioms polynomialJacobianRow_apply
#print axioms hasFDerivAt_mvEval
#print axioms projectiveLocalResidual
#print axioms projectiveLocalResidual_contDiff
#print axioms homogeneousEval_iff_all
#print axioms finiteGenerators
#print axioms finiteGenerators_span
#print axioms finiteGeneratorEval_iff
#print axioms finiteAffineZeroChart
#print axioms swapRestrictions
#print axioms projectiveFiniteChart
#print axioms projectiveFiniteChart_open
#print axioms projectiveFiniteChart_cover
#print axioms insertOne
#print axioms insertOne_mem
#print axioms continuous_insertOne
#print axioms hyperplaneCoordinates
#print axioms affineChart
#print axioms chartTransition
#print axioms dehomogenize
#print axioms dehomogenize_eval
#print axioms affineChart_eval_zero_iff
#print axioms affineZeroChart
#print axioms mk_mem_chartDomain
#print axioms isOpen_chartDomain
#print axioms chartDomain_cover
#print axioms chartForward
#print axioms chartForward_mk
#print axioms chartBackward
#print axioms chartForward_backward
#print axioms chartBackward_forward
#print axioms continuous_chartForward
#print axioms continuous_chartBackward
#print axioms chartHomeomorph
#print axioms chartForward_eval_zero_iff
#print axioms zeroChartHomeomorph
end ATK.HodgeProjectiveCharts20261230
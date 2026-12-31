import ATK.HodgeAnalitico
import ATK.HodgeOficial
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
open MvPolynomial Topology AlgebraicGeometry CategoryTheory
open ATK.HodgeAnalitico ATK.HodgeOficial
open scoped BigOperators
namespace ATK.HodgeProjectiveRay20261230
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev P (N : ℕ) := MvPolynomial (Fin (N+1)) ℂ
noncomputable def rayEval {N : ℕ} (v : V N) : P N →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X)

theorem rayEval_monomial {N : ℕ} (v : V N) (m : Fin (N+1) →₀ ℕ) (r : ℂ) :
    rayEval v (monomial m r) = Polynomial.C (eval v (monomial m r)) * Polynomial.X ^ m.degree := by
  classical
  simp only [rayEval, eval₂Hom_monomial, eval_monomial, Finsupp.prod, mul_pow,
    Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.degree_apply]
  rw [map_mul]
  ring

theorem rayEval_coeff {N : ℕ} (v : V N) (f : P N) (n : ℕ) :
    (rayEval v f).coeff n = eval v (homogeneousComponent n f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [rayEval_monomial, Polynomial.coeff_C_mul_X_pow,
      homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)]
    by_cases h : n = m.degree
    · simp [h]
    · simp [h]
  | add f g hf hg =>
    rw [map_add, Polynomial.coeff_add, map_add, map_add, hf, hg]

theorem rayEval_eq_zero_iff {N : ℕ} (v : V N) (f : P N) :
    rayEval v f = 0 ↔ ∀ n, eval v (homogeneousComponent n f) = 0 := by
  constructor
  · intro hf n
    rw [← rayEval_coeff, hf, Polynomial.coeff_zero]
  · intro hf
    ext n
    rw [rayEval_coeff, hf n, Polynomial.coeff_zero]

theorem rayEval_homogeneous_zero_iff {N : ℕ} (v : V N) (f : P N) (d : ℕ)
    (hf : f.IsHomogeneous d) : rayEval v f = 0 ↔ eval v f = 0 := by
  rw [rayEval_eq_zero_iff]
  constructor
  · intro h
    simpa [homogeneousComponent_eq_self hf] using h d
  · intro h n
    rw [homogeneousComponent_of_mem hf]
    by_cases hn : n = d <;> simp [hn,h]

noncomputable def rayIdeal {N : ℕ} (v : V N) :
    HomogeneousIdeal (homogeneousSubmodule (Fin (N+1)) ℂ) where
  toSubmodule := RingHom.ker (rayEval v)
  is_homogeneous' := by
    intro n f hf
    change rayEval v f = 0 at hf
    change rayEval v (DirectSum.decompose (homogeneousSubmodule (Fin (N+1)) ℂ) f n) = 0
    change rayEval v (MvPolynomial.decomposition.decompose' f n : P N) = 0
    rw [MvPolynomial.decomposition.decompose'_apply]
    apply (rayEval_homogeneous_zero_iff v _ n (homogeneousComponent_isHomogeneous n f)).mpr
    exact (rayEval_eq_zero_iff v f).mp hf n

theorem rayIdeal_prime {N : ℕ} (v : V N) : (rayIdeal v).toIdeal.IsPrime :=
  RingHom.ker_isPrime (rayEval v)

theorem rayIdeal_not_irrelevant {N : ℕ} (v : V N) (hv : v ≠ 0) :
    ¬HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (N+1)) ℂ) ≤ rayIdeal v := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  intro hh
  have hX := hh (HomogeneousIdeal.mem_irrelevant_of_mem
    (homogeneousSubmodule (Fin (N+1)) ℂ) (by decide : 0 < (1:ℕ)) (isHomogeneous_X ℂ i))
  change rayEval v (X i) = 0 at hX
  apply hi
  simpa using (rayEval_homogeneous_zero_iff v _ 1 (isHomogeneous_X ℂ i)).mp hX

noncomputable def rayPoint {N : ℕ} (v : V N) (hv : v ≠ 0) :
    ProjectiveSpectrum (homogeneousSubmodule (Fin (N+1)) ℂ) where
  asHomogeneousIdeal := rayIdeal v
  isPrime := rayIdeal_prime v
  not_irrelevant_le := rayIdeal_not_irrelevant v hv

theorem rayIdeal_smul {N : ℕ} (v : V N) (c : ℂ) (hc : c ≠ 0) :
    rayIdeal (c • v) = rayIdeal v := by
  apply HomogeneousIdeal.ext
  ext f
  change rayEval (c • v) f = 0 ↔ rayEval v f = 0
  simp only [rayEval_eq_zero_iff]
  exact forall_congr' fun n => eval_smul_eq_zero_iff (homogeneousComponent_isHomogeneous n f) hc v

noncomputable def analyticToSpectrum {N : ℕ} :
    PN N → ProjectiveSpectrum (homogeneousSubmodule (Fin (N+1)) ℂ) :=
  Projectivization.lift (fun v => rayPoint v.1 v.2) (by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ t rfl
    have ht : t ≠ 0 := by rintro rfl; simp at ha
    apply ProjectiveSpectrum.ext
    exact rayIdeal_smul b t ht)

theorem analyticToSpectrum_mk {N : ℕ} (v : V N) (hv : v ≠ 0) :
    analyticToSpectrum (Projectivization.mk ℂ v hv) = rayPoint v hv := by
  simp [analyticToSpectrum]

theorem analyticToSpectrum_homogeneous_mem {N : ℕ} (x : PN N) (f : P N) (d : ℕ)
    (hf : f.IsHomogeneous d) :
    f ∈ (analyticToSpectrum x).asHomogeneousIdeal ↔ eval x.rep f = 0 := by
  rw [← x.mk_rep, analyticToSpectrum_mk]
  change rayEval x.rep f = 0 ↔ _
  rw [rayEval_homogeneous_zero_iff x.rep f d hf]
  have hrep : (Projectivization.mk ℂ x.rep x.rep_nonzero).rep = x.rep := congrArg Projectivization.rep x.mk_rep
  rw [hrep]

theorem analyticToSpectrum_zeroLocus {N : ℕ} (I : Ideal (P N))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (N+1)) ℂ)) :
    analyticToSpectrum ⁻¹' ProjectiveSpectrum.zeroLocus
      (homogeneousSubmodule (Fin (N+1)) ℂ) I = Zeros I := by
  ext x
  change (I : Set (P N)) ⊆ (analyticToSpectrum x).asHomogeneousIdeal ↔ _
  constructor
  · intro h f hf d hd
    exact (analyticToSpectrum_homogeneous_mem x f d hd).mp (h hf)
  · intro h f hf
    change f ∈ (analyticToSpectrum x).asHomogeneousIdeal.toIdeal
    rw [mem_iff_homogeneousComponent_mem (analyticToSpectrum x).asHomogeneousIdeal.isHomogeneous f]
    intro n
    exact (analyticToSpectrum_homogeneous_mem x _ n (homogeneousComponent_isHomogeneous n f)).mpr
      (h _ (homogeneousComponent_mem_of_mem hI hf n) n (homogeneousComponent_isHomogeneous n f))

/-- Different complex projective rays determine different genuine scheme points. -/
theorem analyticToSpectrum_injective (N : ℕ) :
    Function.Injective (analyticToSpectrum (N := N)) := by
  intro p q hpq
  let v := p.rep
  let w := q.rep
  have hv : v ≠ 0 := p.rep_nonzero
  have hw : w ≠ 0 := q.rep_nonzero
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hvk : v k ≠ 0 := by
    intro hz
    have h1 : X k ∈ (analyticToSpectrum p).asHomogeneousIdeal :=
      (analyticToSpectrum_homogeneous_mem p _ 1 (isHomogeneous_X ℂ k)).mpr (by simpa [v] using hz)
    rw [hpq] at h1
    have h2 := (analyticToSpectrum_homogeneous_mem q _ 1 (isHomogeneous_X ℂ k)).mp h1
    exact hk (by simpa [w] using h2)
  have hcross (i : Fin (N+1)) : w k * v i = w i * v k := by
    let f : P N := C (w k) * X i - C (w i) * X k
    have hf : f.IsHomogeneous 1 := by
      exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    have hq : f ∈ (analyticToSpectrum q).asHomogeneousIdeal :=
      (analyticToSpectrum_homogeneous_mem q _ 1 hf).mpr (by simp [f,w,mul_comm])
    rw [← hpq] at hq
    have hh := (analyticToSpectrum_homogeneous_mem p _ 1 hf).mp hq
    simpa [f,v,sub_eq_zero] using hh
  rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (v k / w k) (div_ne_zero hvk hk), ?_⟩
  funext i
  change v k / w k * w i = v i
  apply (div_mul_eq_mul_div _ _ _).trans
  apply (div_eq_iff hk).mpr
  rw [mul_comm (v k) (w i), mul_comm (v i) (w k)]
  exact (hcross i).symm

theorem analyticToSpectrum_continuous (N : ℕ) :
    Continuous (analyticToSpectrum (N := N)) := by
  rw [continuous_iff_isClosed]
  intro Z hZ
  obtain ⟨s,rfl⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus
    (homogeneousSubmodule (Fin (N+1)) ℂ) Z).mp hZ
  rw [← (isQuotientMap_mk' N).isClosed_preimage]
  have heq : (Projectivization.mk' ℂ : {v : V N // v ≠ 0} → PN N) ⁻¹'
      (analyticToSpectrum ⁻¹' ProjectiveSpectrum.zeroLocus
        (homogeneousSubmodule (Fin (N+1)) ℂ) s) =
      ⋂ f ∈ s, ⋂ n : ℕ, {v : {v : V N // v ≠ 0} | eval v.1 (homogeneousComponent n f) = 0} := by
    ext ⟨v,hv⟩
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
    change s ⊆ (analyticToSpectrum (Projectivization.mk ℂ v hv)).asHomogeneousIdeal ↔ _
    rw [analyticToSpectrum_mk]
    constructor
    · intro h f hf
      exact (rayEval_eq_zero_iff v f).mp (h hf)
    · intro h f hf
      exact (rayEval_eq_zero_iff v f).mpr (h f hf)
  rw [heq]
  exact isClosed_biInter fun f _ => isClosed_iInter fun n => isClosed_eq
    ((MvPolynomial.continuous_eval (homogeneousComponent n f)).comp continuous_subtype_val)
    continuous_const

theorem irrelevant_le_span_variables (N : ℕ) :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (N+1)) ℂ)).toIdeal ≤
      Ideal.span (Set.range (X : Fin (N+1) → P N)) := by
  intro f hf
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hf' : homogeneousComponent 0 f = 0 := by
    change (DirectSum.decompose (homogeneousSubmodule (Fin (N+1)) ℂ) f 0 : P N) = 0 at hf
    change (MvPolynomial.decomposition.decompose' f 0 : P N) = 0 at hf
    rwa [MvPolynomial.decomposition.decompose'_apply] at hf
  have hconst : f.coeff 0 = 0 := by
    have he := congrArg (fun p : P N => p.coeff 0) hf'
    simpa [coeff_homogeneousComponent] using he
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact mem_support_iff.mp hm hconst
  have hmn : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm0 (Finsupp.ext h)
  obtain ⟨i,hi⟩ := hmn
  exact ⟨i,Set.mem_univ i,hi⟩

/-- The ray ideal is maximal among relevant homogeneous primes, making the
analytic image a genuine closed scheme point. -/
theorem rayIdeal_maximal_relevant {N : ℕ} (v : V N)
    (q : ProjectiveSpectrum (homogeneousSubmodule (Fin (N+1)) ℂ))
    (hle : rayIdeal v ≤ q.asHomogeneousIdeal) :
    q.asHomogeneousIdeal = rayIdeal v := by
  classical
  obtain ⟨k,hk⟩ : ∃ k, X k ∉ q.asHomogeneousIdeal := by
    by_contra! h
    apply q.not_irrelevant_le
    exact (irrelevant_le_span_variables N).trans (Ideal.span_le.mpr (by
      rintro f ⟨i,rfl⟩
      exact h i))
  have hvk : v k ≠ 0 := by
    intro hz
    apply hk
    apply hle
    change rayEval v (X k) = 0
    exact (rayEval_homogeneous_zero_iff v _ 1 (isHomogeneous_X ℂ k)).mpr (by simpa using hz)
  apply le_antisymm _ hle
  intro f hf
  change rayEval v f = 0
  rw [rayEval_eq_zero_iff]
  intro n
  let g := homogeneousComponent n f
  have hg : g.IsHomogeneous n := homogeneousComponent_isHomogeneous n f
  have hqg : g ∈ q.asHomogeneousIdeal :=
    homogeneousComponent_mem_of_mem q.asHomogeneousIdeal.isHomogeneous hf n
  change eval v g = 0
  by_contra hn
  let c := eval v g / v k ^ n
  have hc : c ≠ 0 := div_ne_zero hn (pow_ne_zero _ hvk)
  have hdiff : g - C c * X k ^ n ∈ rayIdeal v := by
    change rayEval v (g - C c * X k ^ n) = 0
    apply (rayEval_homogeneous_zero_iff v _ n (hg.sub (isHomogeneous_C_mul_X_pow c k n))).mpr
    simp [c, hvk]
  have hqmon : C c * X k ^ n ∈ q.asHomogeneousIdeal := by
    change C c * X k ^ n ∈ q.asHomogeneousIdeal.toIdeal
    convert sub_mem (show g ∈ q.asHomogeneousIdeal.toIdeal from hqg)
      (show g - C c * X k ^ n ∈ q.asHomogeneousIdeal.toIdeal from hle hdiff) using 1
    ring
  have hqpow : X k ^ n ∈ q.asHomogeneousIdeal := by
    have he : C c ∉ q.asHomogeneousIdeal := by
      intro hh
      have hu : IsUnit (C c : P N) := (isUnit_iff_ne_zero.mpr hc).map C
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hh hu)
    exact (q.isPrime.mul_mem_iff_mem_or_mem.mp hqmon).resolve_left he
  exact hk (q.isPrime.mem_of_pow_mem n hqpow)

theorem rayPoint_isClosed {N : ℕ} (v : V N) (hv : v ≠ 0) :
    IsClosed ({rayPoint v hv} : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin (N+1)) ℂ))) := by
  have heq : ({rayPoint v hv} : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin (N+1)) ℂ))) =
    ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin (N+1)) ℂ)
      (rayIdeal v : Set (P N)) := by
    ext q
    change q = rayPoint v hv ↔ rayIdeal v ≤ q.asHomogeneousIdeal
    constructor
    · rintro rfl; exact le_rfl
    · intro hle
      apply ProjectiveSpectrum.ext
      exact rayIdeal_maximal_relevant v q hle
  rw [heq]
  exact ProjectiveSpectrum.isClosed_zeroLocus _ _

theorem analyticToSpectrum_isClosedPoint {N : ℕ} (p : PN N) :
    IsClosed ({analyticToSpectrum p} : Set (ProjectiveSpectrum
      (homogeneousSubmodule (Fin (N+1)) ℂ))) := by
  rw [← p.mk_rep, analyticToSpectrum_mk]
  exact rayPoint_isClosed p.rep p.rep_nonzero

/-- A relevant homogeneous prime has a nonzero complex evaluation point
specializing it. Strong affine Nullstellensatz provides a point outside the
hyperplane selected by relevance. -/
theorem spectrum_has_ray_specialization {N : ℕ}
    (q : ProjectiveSpectrum (homogeneousSubmodule (Fin (N+1)) ℂ)) :
    ∃ v : V N, ∃ hv : v ≠ 0, q.asHomogeneousIdeal ≤ (rayPoint v hv).asHomogeneousIdeal := by
  classical
  obtain ⟨k,hk⟩ : ∃ k : Fin (N+1), X k ∉ q.asHomogeneousIdeal := by
    by_contra! h
    apply q.not_irrelevant_le
    exact (irrelevant_le_span_variables N).trans (Ideal.span_le.mpr (by
      rintro f ⟨i,rfl⟩
      exact h i))
  let I := q.asHomogeneousIdeal.toIdeal
  have he : ∃ v ∈ MvPolynomial.zeroLocus ℂ I, v k ≠ 0 := by
    by_contra! hz
    apply hk
    change X k ∈ I
    have hrad : I.radical = I := q.isPrime.radical
    rw [← hrad, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro v hv
    simp [hz v hv]
  obtain ⟨v,hv,hvk⟩ := he
  have hvne : v ≠ 0 := fun h => hvk (congrFun h k)
  refine ⟨v,hvne,?_⟩
  intro f hf
  change rayEval v f = 0
  rw [rayEval_eq_zero_iff]
  intro d
  have hd : homogeneousComponent d f ∈ I :=
    homogeneousComponent_mem_of_mem q.asHomogeneousIdeal.isHomogeneous hf d
  have hh := MvPolynomial.mem_zeroLocus_iff.mp hv _ hd
  exact hh

/-- Every genuine closed projective scheme point is obtained by the analytic
ray construction. No coordinates or model correspondence are assumed. -/
theorem analyticToSpectrum_surjective_closed {N : ℕ}
    (q : ProjectiveSpectrum (homogeneousSubmodule (Fin (N+1)) ℂ))
    (hq : IsClosed ({q} : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin (N+1)) ℂ)))) :
    ∃ p : PN N, analyticToSpectrum p = q := by
  obtain ⟨v,hv,h⟩ := spectrum_has_ray_specialization q
  have hh : rayPoint v hv ∈ closure ({q} : Set (ProjectiveSpectrum
    (homogeneousSubmodule (Fin (N+1)) ℂ))) := by
    rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      ProjectiveSpectrum.vanishingIdeal_singleton]
    exact h
  rw [hq.closure_eq, Set.mem_singleton_iff] at hh
  exact ⟨Projectivization.mk ℂ v hv, (analyticToSpectrum_mk v hv).trans hh⟩

/-- The analytic projective rays are exactly the closed points of the
scheme projective spectrum. This is the previously missing set-level geometry. -/
noncomputable def analyticEquivClosedSpectrum (N : ℕ) :
    PN N ≃ {q : ProjectiveSpectrum (homogeneousSubmodule (Fin (N+1)) ℂ) //
      IsClosed ({q} : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin (N+1)) ℂ)))} :=
  Equiv.ofBijective (fun p => ⟨analyticToSpectrum p,analyticToSpectrum_isClosedPoint p⟩)
    ⟨fun _ _ h => analyticToSpectrum_injective N (congrArg Subtype.val h),
      fun q => by
        obtain ⟨p,hp⟩ := analyticToSpectrum_surjective_closed q.1 q.2
        exact ⟨p,Subtype.ext hp⟩⟩

/-- The underlying point map of the actual projective scheme of HodgeOficial. -/
noncomputable def analyticToProjectiveScheme (N : ℕ) : PN N → espacoProjetivo N :=
  analyticToSpectrum

theorem analyticToProjectiveScheme_continuous (N : ℕ) :
    Continuous (analyticToProjectiveScheme N) :=
  analyticToSpectrum_continuous N

/-- The image ideal of an actual closed immersion is recovered from its Zariski
closed image; a preselected homogeneous-ideal presentation is unnecessary. -/
noncomputable def embeddingIdeal (W : VariedadeProjetivaLisa) (N : ℕ)
    (i : W.X ⟶ espacoProjetivo N) :
    HomogeneousIdeal (homogeneousSubmodule (Fin (N+1)) ℂ) :=
  ProjectiveSpectrum.vanishingIdeal (Set.range i)

theorem embeddingIdeal_zeroLocus (W : VariedadeProjetivaLisa) (N : ℕ)
    (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i] :
    ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin (N+1)) ℂ)
      (embeddingIdeal W N i : Set (P N)) = Set.range i := by
  rw [embeddingIdeal, ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  change closure (Set.range i : Set (espacoProjetivo N)) = Set.range i
  exact i.isClosedEmbedding.isClosed_range.closure_eq

theorem embeddedRay_preimage (W : VariedadeProjetivaLisa) (N : ℕ)
    (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i] :
    analyticToSpectrum ⁻¹' (Set.range i) = Zeros (embeddingIdeal W N i).toIdeal := by
  exact (congrArg (Set.preimage (analyticToSpectrum (N := N)))
    (embeddingIdeal_zeroLocus W N i)).symm.trans
    (analyticToSpectrum_zeroLocus _ (embeddingIdeal W N i).isHomogeneous)

/-- The closed points of the original projective scheme, identified by an actual
closed immersion with explicit classical complex projective zero loci. -/
noncomputable def embeddedClosedPointToAnalytic (W : VariedadeProjetivaLisa) (N : ℕ)
    (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i] :
    {x : W.X // IsClosed ({x} : Set W.X)} → Zeros (embeddingIdeal W N i).toIdeal := fun x => by
  classical
  have hclosed : IsClosed ({i x.1} : Set (espacoProjetivo N)) := by
    simpa using i.isClosedEmbedding.isClosedMap ({x.1} : Set W.X) x.2
  let q : {y : ProjectiveSpectrum (homogeneousSubmodule (Fin (N+1)) ℂ) //
      IsClosed ({y} : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin (N+1)) ℂ)))} :=
    ⟨i x.1,hclosed⟩
  let p := (analyticEquivClosedSpectrum N).symm q
  have hp : analyticToSpectrum p = i x.1 :=
    congrArg Subtype.val ((analyticEquivClosedSpectrum N).apply_symm_apply q)
  refine ⟨p,?_⟩
  rw [← embeddedRay_preimage W N i]
  exact ⟨x.1,hp.symm⟩

theorem embeddedClosedPointToAnalytic_spec (W : VariedadeProjetivaLisa) (N : ℕ)
    (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i]
    (x : {x : W.X // IsClosed ({x} : Set W.X)}) :
    analyticToSpectrum (embeddedClosedPointToAnalytic W N i x).1 = i x.1 := by
  classical
  unfold embeddedClosedPointToAnalytic
  exact congrArg Subtype.val ((analyticEquivClosedSpectrum N).apply_symm_apply _)

theorem embeddedClosedPointToAnalytic_bijective (W : VariedadeProjetivaLisa) (N : ℕ)
    (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i] :
    Function.Bijective (embeddedClosedPointToAnalytic W N i) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply i.isClosedEmbedding.injective
    have hh := congrArg (fun p => analyticToSpectrum p.1) h
    rw [embeddedClosedPointToAnalytic_spec, embeddedClosedPointToAnalytic_spec] at hh
    exact hh
  · intro p
    have hp : p.1 ∈ analyticToSpectrum ⁻¹' (Set.range i) :=
      Eq.mpr (congrArg (fun s : Set (PN N) => p.1 ∈ s) (embeddedRay_preimage W N i)) p.2
    obtain ⟨x,hx⟩ := hp
    have hclosed : IsClosed ({x} : Set W.X) := by
      apply (i.isClosedEmbedding.isClosed_iff_image_isClosed).mpr
      rw [Set.image_singleton, hx]
      exact analyticToSpectrum_isClosedPoint p.1
    refine ⟨⟨x,hclosed⟩,Subtype.ext ?_⟩
    apply analyticToSpectrum_injective N
    rw [embeddedClosedPointToAnalytic_spec]
    exact hx

/-- Genuine set-level analytification for every supplied projective embedding:
its analytic complex zero locus is in bijection with the original scheme's
closed points. The classical topology lives on the left-hand zero locus. -/
noncomputable def embeddedAnalytificationEquiv (W : VariedadeProjetivaLisa) (N : ℕ)
    (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i] :
    Zeros (embeddingIdeal W N i).toIdeal ≃ {x : W.X // IsClosed ({x} : Set W.X)} :=
  (Equiv.ofBijective _ (embeddedClosedPointToAnalytic_bijective W N i)).symm

theorem embeddedAnalytification_compact (W : VariedadeProjetivaLisa) (N : ℕ)
    (i : W.X ⟶ espacoProjetivo N) :
    CompactSpace (Zeros (embeddingIdeal W N i).toIdeal) :=
  compactSpace_XC _

/-- Choose a projective embedding from the genuine projectivity field; no
presentation parameter needs to be supplied externally. -/
noncomputable def chosenProjectiveN (W : VariedadeProjetivaLisa) : ℕ :=
  W.projetiva.choose

noncomputable def chosenProjectiveEmbedding (W : VariedadeProjetivaLisa) :
    W.X ⟶ espacoProjetivo (chosenProjectiveN W) :=
  W.projetiva.choose_spec.choose

theorem chosenProjectiveEmbedding_closed (W : VariedadeProjetivaLisa) :
    IsClosedImmersion (chosenProjectiveEmbedding W) :=
  W.projetiva.choose_spec.choose_spec

/-- Real classical projective analytification via a chosen projective
embedding, with exactly the type of the original ConstrucoesHodge.an field. -/
noncomputable def projectiveAnalytification (W : VariedadeProjetivaLisa) : TopCat.{0} :=
  XC (embeddingIdeal W (chosenProjectiveN W) (chosenProjectiveEmbedding W)).toIdeal

theorem projectiveAnalytification_compact (W : VariedadeProjetivaLisa) :
    CompactSpace (projectiveAnalytification W) :=
  compactSpace_XC _

theorem projectiveAnalytification_t2 (W : VariedadeProjetivaLisa) :
    T2Space (projectiveAnalytification W) := by
  letI : T2Space (PN (chosenProjectiveN W)) := t2Space_PN _
  change T2Space (Zeros _)
  infer_instance

noncomputable def projectiveAnalytification_equivClosed (W : VariedadeProjetivaLisa) :
    projectiveAnalytification W ≃ {x : W.X // IsClosed ({x} : Set W.X)} := by
  letI := chosenProjectiveEmbedding_closed W
  exact embeddedAnalytificationEquiv W _ (chosenProjectiveEmbedding W)

/-- The map to the original scheme is continuous from the classical
analytic topology to the Zariski topology. -/
noncomputable def projectiveAnalytification_toScheme (W : VariedadeProjetivaLisa) :
    projectiveAnalytification W → W.X :=
  fun p => (projectiveAnalytification_equivClosed W p).1

theorem projectiveAnalytification_toScheme_spec (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) :
    chosenProjectiveEmbedding W (projectiveAnalytification_toScheme W p) =
      analyticToSpectrum p.1 := by
  letI := chosenProjectiveEmbedding_closed W
  let e := embeddedAnalytificationEquiv W _ (chosenProjectiveEmbedding W)
  have hh : embeddedClosedPointToAnalytic W _ (chosenProjectiveEmbedding W) (e p) = p :=
    e.symm_apply_apply p
  have he := embeddedClosedPointToAnalytic_spec W _ (chosenProjectiveEmbedding W) (e p)
  rw [hh] at he
  exact he.symm

theorem projectiveAnalytification_toScheme_continuous (W : VariedadeProjetivaLisa) :
    Continuous (projectiveAnalytification_toScheme W) := by
  letI := chosenProjectiveEmbedding_closed W
  apply (chosenProjectiveEmbedding W).isClosedEmbedding.isInducing.continuous_iff.mpr
  have he : (chosenProjectiveEmbedding W : W.X → espacoProjetivo (chosenProjectiveN W)) ∘
      projectiveAnalytification_toScheme W = analyticToSpectrum ∘ Subtype.val := by
    funext p
    exact projectiveAnalytification_toScheme_spec W p
  rw [he]
  exact (analyticToSpectrum_continuous _).comp continuous_subtype_val

/-- Smoothness makes the scheme locally of finite type over the algebraically
closed field ℂ, identifying genuine ℂ-valued scheme morphisms with the explicit
classical analytic points. -/
noncomputable def projectiveAnalytification_equivComplexPoints (W : VariedadeProjetivaLisa) :
    projectiveAnalytification W ≃
      {f : Spec (CommRingCat.of ℂ) ⟶ W.X // f ≫ W.estrutura = 𝟙 _} := by
  letI : SmoothOfRelativeDimension W.n W.estrutura := W.lisa
  letI : Smooth W.estrutura := SmoothOfRelativeDimension.smooth W.n W.estrutura
  exact (projectiveAnalytification_equivClosed W).trans (pointEquivClosedPoint W.estrutura).symm

theorem projectiveAnalytification_complexPoint_eval (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) :
    ((projectiveAnalytification_equivComplexPoints W p).1) (IsLocalRing.closedPoint ℂ) =
      projectiveAnalytification_toScheme W p := by
  letI : SmoothOfRelativeDimension W.n W.estrutura := W.lisa
  letI : Smooth W.estrutura := SmoothOfRelativeDimension.smooth W.n W.estrutura
  exact pointOfClosedPoint_apply W.estrutura _ _ _

theorem projectiveAnalytification_range (W : VariedadeProjetivaLisa) :
    Set.range (projectiveAnalytification_toScheme W) = closedPoints W.X := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact (projectiveAnalytification_equivClosed W p).2
  · intro hx
    obtain ⟨p,hp⟩ := (projectiveAnalytification_equivClosed W).surjective ⟨x,hx⟩
    exact ⟨p,congrArg Subtype.val hp⟩

theorem projectiveAnalytification_dense (W : VariedadeProjetivaLisa) :
    DenseRange (projectiveAnalytification_toScheme W) := by
  letI : SmoothOfRelativeDimension W.n W.estrutura := W.lisa
  letI : Smooth W.estrutura := SmoothOfRelativeDimension.smooth W.n W.estrutura
  letI : JacobsonSpace W.X := LocallyOfFiniteType.jacobsonSpace W.estrutura
  rw [denseRange_iff_closure_range, projectiveAnalytification_range, closure_closedPoints]

/-- Every nonempty Zariski locally closed locus contains an analytic point.
In particular this holds on the closure of every irreducible generic point. -/
theorem projectiveAnalytification_meets (W : VariedadeProjetivaLisa) (Z : Set W.X)
    (hne : Z.Nonempty) (hZ : IsLocallyClosed Z) :
    ∃ p : projectiveAnalytification W, projectiveAnalytification_toScheme W p ∈ Z := by
  letI : SmoothOfRelativeDimension W.n W.estrutura := W.lisa
  letI : Smooth W.estrutura := SmoothOfRelativeDimension.smooth W.n W.estrutura
  letI : JacobsonSpace W.X := LocallyOfFiniteType.jacobsonSpace W.estrutura
  obtain ⟨x,hx,hclosed⟩ := nonempty_inter_closedPoints hne hZ
  have hxr : x ∈ Set.range (projectiveAnalytification_toScheme W) := by
    rw [projectiveAnalytification_range]
    exact hclosed
  obtain ⟨p,rfl⟩ := hxr
  exact ⟨p,hx⟩

theorem projectiveAnalytification_specializes (W : VariedadeProjetivaLisa) (x : W.X) :
    ∃ p : projectiveAnalytification W, projectiveAnalytification_toScheme W p ∈ closure {x} :=
  projectiveAnalytification_meets W _ ⟨x,subset_closure (Set.mem_singleton x)⟩
    isClosed_closure.isLocallyClosed

theorem projectiveAnalytification_nonempty_iff (W : VariedadeProjetivaLisa) :
    Nonempty (projectiveAnalytification W) ↔ Nonempty W.X := by
  constructor
  · rintro ⟨p⟩
    exact ⟨projectiveAnalytification_toScheme W p⟩
  · rintro ⟨x⟩
    obtain ⟨p,_⟩ := projectiveAnalytification_specializes W x
    exact ⟨p⟩

/-- Fill the original analytic-space field, retaining exactly the two
remaining geometric constructions as inputs rather than replacing their types. -/
noncomputable def withProjectiveAnalytification
    (hodge : ∀ W p, ATK.L3Base.HodgeStructure (H2p (projectiveAnalytification W) p) (2 * (p : ℤ)))
    (cl : ∀ W p, AlgebraicCycle W.X ℚ → H2p (projectiveAnalytification W) p) :
    ConstrucoesHodge :=
  ⟨projectiveAnalytification,hodge,cl⟩

#print axioms projectiveAnalytification_equivComplexPoints
#print axioms projectiveAnalytification_complexPoint_eval
#print axioms projectiveAnalytification_range
#print axioms projectiveAnalytification_dense
#print axioms projectiveAnalytification_meets
#print axioms projectiveAnalytification_specializes
#print axioms projectiveAnalytification_nonempty_iff
#print axioms withProjectiveAnalytification
#print axioms chosenProjectiveN
#print axioms chosenProjectiveEmbedding
#print axioms chosenProjectiveEmbedding_closed
#print axioms projectiveAnalytification
#print axioms projectiveAnalytification_compact
#print axioms projectiveAnalytification_t2
#print axioms projectiveAnalytification_equivClosed
#print axioms projectiveAnalytification_toScheme
#print axioms projectiveAnalytification_toScheme_spec
#print axioms projectiveAnalytification_toScheme_continuous
#print axioms analyticToProjectiveScheme
#print axioms analyticToProjectiveScheme_continuous
#print axioms embeddingIdeal
#print axioms embeddingIdeal_zeroLocus
#print axioms embeddedRay_preimage
#print axioms embeddedClosedPointToAnalytic
#print axioms embeddedClosedPointToAnalytic_spec
#print axioms embeddedClosedPointToAnalytic_bijective
#print axioms embeddedAnalytificationEquiv
#print axioms embeddedAnalytification_compact
#print axioms spectrum_has_ray_specialization
#print axioms analyticToSpectrum_surjective_closed
#print axioms analyticEquivClosedSpectrum
#print axioms irrelevant_le_span_variables
#print axioms rayIdeal_maximal_relevant
#print axioms rayPoint_isClosed
#print axioms analyticToSpectrum_isClosedPoint
#print axioms analyticToSpectrum_injective
#print axioms analyticToSpectrum_continuous
#print axioms rayEval
#print axioms rayEval_monomial
#print axioms rayEval_coeff
#print axioms rayEval_eq_zero_iff
#print axioms rayEval_homogeneous_zero_iff
#print axioms rayIdeal
#print axioms rayIdeal_prime
#print axioms rayIdeal_not_irrelevant
#print axioms rayPoint
#print axioms rayIdeal_smul
#print axioms analyticToSpectrum
#print axioms analyticToSpectrum_mk
#print axioms analyticToSpectrum_homogeneous_mem
#print axioms analyticToSpectrum_zeroLocus
end ATK.HodgeProjectiveRay20261230
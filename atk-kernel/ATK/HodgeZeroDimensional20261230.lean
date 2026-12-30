import ATK.HodgeProjectiveRay20261230
import ATK.HodgeDegreeZeroClassMap20261230
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalStructure

open AlgebraicGeometry CategoryTheory Topology
open ATK.HodgeOficial ATK.HodgeOfficialCycleLinear ATK.HodgeComponentsZero20261230
open ATK.HodgeDegreeZeroClassMap20261230 ATK.HodgeProjectiveRay20261230
open ATK.HodgeOfficialVanishing ATK.Conditional.Hodge
namespace ATK.HodgeZeroDimensional20261230

theorem ringHom_etale_quasiFinite {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (h : g.Etale) : g.QuasiFinite := by
  letI := g.toAlgebra
  letI : Algebra.Etale R S := h.toAlgebra
  exact (inferInstance : Algebra.QuasiFinite R S)

/-- Smooth relative dimension zero gives a locally quasi-finite structural
morphism; the proof supplies the ring-theoretic quasi-finiteness itself. -/
theorem zeroDim_locallyQuasiFinite (W : VariedadeProjetivaLisa) (hW : W.n = 0) :
    LocallyQuasiFinite W.estrutura := by
  letI : SmoothOfRelativeDimension 0 W.estrutura := hW ▸ W.lisa
  letI : Etale W.estrutura := (Etale.iff_smoothOfRelativeDimension_zero _).mpr inferInstance
  constructor
  intro U hU V hV e
  exact ringHom_etale_quasiFinite _ (W.estrutura.etale_appLE hU hV e)

theorem zeroDim_scheme_discrete (W : VariedadeProjetivaLisa) (hW : W.n = 0) :
    DiscreteTopology W.X := by
  letI := zeroDim_locallyQuasiFinite W hW
  letI : IsLocallyArtinian W.X := IsLocallyArtinian.of_locallyQuasiFinite W.estrutura
  infer_instance

theorem zeroDim_scheme_finite (W : VariedadeProjetivaLisa) (hW : W.n = 0) : Finite W.X := by
  letI := zeroDim_scheme_discrete W hW
  letI : CompactSpace W.X := variety_compact W
  exact finite_of_compact_of_discrete

theorem zeroDim_allClosed (W : VariedadeProjetivaLisa) (hW : W.n = 0) (x : W.X) :
    IsClosed ({x} : Set W.X) := by
  letI := zeroDim_scheme_discrete W hW
  exact isClosed_discrete _

attribute [local instance] specializationOrder in
theorem zeroDim_allGeneric (W : VariedadeProjetivaLisa) (hW : W.n = 0) (x : W.X) :
    ringKrullDim (W.X.presheaf.stalk x) = 0 := by
  letI := zeroDim_scheme_discrete W hW
  rw [ringKrullDim_stalk_eq_coheight]
  have hx : Order.coheight x = 0 := by
    rw [Order.coheight_eq_zero]
    intro y hy
    have he : y = x := Specializes.eq hy
    exact he.le
  simp [hx]

theorem zeroDim_analytic_finite (W : VariedadeProjetivaLisa) (hW : W.n = 0) :
    Finite (projectiveAnalytification W) := by
  letI := zeroDim_scheme_finite W hW
  exact Finite.of_injective (projectiveAnalytification_equivClosed W)
    (projectiveAnalytification_equivClosed W).injective

theorem zeroDim_analytic_discrete (W : VariedadeProjetivaLisa) (hW : W.n = 0) :
    DiscreteTopology (projectiveAnalytification W) := by
  letI := zeroDim_analytic_finite W hW
  letI := projectiveAnalytification_t2 W
  infer_instance

/-- The generic/algebraic point to analytic component correspondence is
constructed without a separate assignment hypothesis in dimension zero. -/
noncomputable def zeroDimAssignment (W : VariedadeProjetivaLisa) (hW : W.n = 0) :
    GenericPoint W → ZerothHomotopy (projectiveAnalytification W) :=
  fun x => ZerothHomotopy.mk ((projectiveAnalytification_equivClosed W).symm
    ⟨x.1,zeroDim_allClosed W hW x.1⟩)

theorem zeroDimAssignment_surjective (W : VariedadeProjetivaLisa) (hW : W.n = 0) :
    Function.Surjective (zeroDimAssignment W hW) := by
  intro i
  obtain ⟨p,rfl⟩ := ZerothHomotopy.mk_surjective i
  let e := projectiveAnalytification_equivClosed W
  refine ⟨⟨(e p).1,zeroDim_allGeneric W hW (e p).1⟩,?_⟩
  change ZerothHomotopy.mk (e.symm ⟨(e p).1,zeroDim_allClosed W hW (e p).1⟩) =
    ZerothHomotopy.mk p
  rw [show (⟨(e p).1,zeroDim_allClosed W hW (e p).1⟩ : {x : W.X // IsClosed ({x} : Set W.X)}) = e p from Subtype.ext rfl]
  rw [e.symm_apply_apply]

/-- Canonical, normalized degree-zero actual cycle map for every smooth
projective zero-dimensional complex scheme. -/
noncomputable def zeroDimCycleMap (W : VariedadeProjetivaLisa) (hW : W.n = 0) :
    AlgebraicCycle W.X ℚ →ₗ[ℚ] H2p (projectiveAnalytification W) 0 :=
  degreeZeroCycleMap W (projectiveAnalytification W) (zeroDimAssignment W hW)

theorem zeroDimCycleMap_surjective (W : VariedadeProjetivaLisa) (hW : W.n = 0)
    (a : H2p (projectiveAnalytification W) 0) :
    ∃ z ∈ CiclosCodim W.X 0, zeroDimCycleMap W hW z = a :=
  degreeZeroCycleMap_surjective_of_genericPoints W _ _
    (zeroDimAssignment_surjective W hW) a

theorem zeroDim_positive_cohomology_zero (W : VariedadeProjetivaLisa) (hW : W.n = 0)
    (p : ℕ) (hp : 0 < p) :
    Subsingleton (H2p (projectiveAnalytification W) p) := by
  letI := zeroDim_analytic_discrete W hW
  exact H2p_subsingleton_of_totallyDisconnected _ p hp

/-- Dimension zero supplies its entire cycle class map, including the positive
degrees whose actual cohomology is zero. -/
noncomputable def zeroDimCycleClass (W : VariedadeProjetivaLisa) (hW : W.n = 0) (p : ℕ) :
    AlgebraicCycle W.X ℚ → H2p (projectiveAnalytification W) p :=
  if hp : p = 0 then fun z => hp.symm ▸ zeroDimCycleMap W hW z else fun _ => 0

/-- Fill all three original geometric fields on the zero-dimensional sector.
Only positive-dimensional varieties retain undetermined Hodge and cycle
constructions. No algebraicity predicate has been altered. -/
noncomputable def withZeroDimensionalConstruction
    (hodge : ∀ W p, W.n ≠ 0 → ATK.L3Base.HodgeStructure
      (H2p (projectiveAnalytification W) p) (2 * (p : ℤ)))
    (cl : ∀ W p, W.n ≠ 0 → AlgebraicCycle W.X ℚ → H2p (projectiveAnalytification W) p) :
    ConstrucoesHodge where
  an := projectiveAnalytification
  hodge W p := if hW : W.n = 0 then ATK.L3Base.puraTipo (p : ℤ) else hodge W p hW
  cl W p := if hW : W.n = 0 then zeroDimCycleClass W hW p else cl W p hW

theorem zeroDim_original_consumer
    (hodge : ∀ W p, W.n ≠ 0 → ATK.L3Base.HodgeStructure
      (H2p (projectiveAnalytification W) p) (2 * (p : ℤ)))
    (cl : ∀ W p, W.n ≠ 0 → AlgebraicCycle W.X ℚ → H2p (projectiveAnalytification W) p)
    (W : VariedadeProjetivaLisa) (hW : W.n = 0) (p : ℕ)
    (a : H2p ((withZeroDimensionalConstruction hodge cl).an W) p) :
    (modelo (withZeroDimensionalConstruction hodge cl)).IsAlgebraic (X := W) (p := p) a := by
  change ∃ z ∈ CiclosCodim W.X p, (withZeroDimensionalConstruction hodge cl).cl W p z = a
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨z,hz,hcl⟩ := zeroDimCycleMap_surjective W hW a
    exact ⟨z,hz,by simpa [withZeroDimensionalConstruction,hW,zeroDimCycleClass] using hcl⟩
  · letI : Subsingleton (H2p ((withZeroDimensionalConstruction hodge cl).an W) p) :=
      zeroDim_positive_cohomology_zero W hW p hp
    exact ⟨0,zero_mem_ciclosCodim _ _,Subsingleton.elim _ _⟩

theorem zeroDimCycleMap_point (W : VariedadeProjetivaLisa) (hW : W.n = 0)
    (x : W.X) (q : ℚ) :
    zeroDimCycleMap W hW (codimSingletonCycle W x q) =
      q • componentClass (projectiveAnalytification W)
        (zeroDimAssignment W hW ⟨x,zeroDim_allGeneric W hW x⟩) :=
  degreeZeroCycleMap_point W _ _ x (zeroDim_allGeneric W hW x) q

/-- Exact B5 consumer: the zero-dimensional sector is removed without
changing the original KnownCases proposition or the positive-dimensional
obligations. -/
theorem knownCases_iff_positive_dim
    (hodge : ∀ W p, W.n ≠ 0 → ATK.L3Base.HodgeStructure
      (H2p (projectiveAnalytification W) p) (2 * (p : ℤ)))
    (cl : ∀ W p, W.n ≠ 0 → AlgebraicCycle W.X ℚ → H2p (projectiveAnalytification W) p) :
    KnownCases (modelo (withZeroDimensionalConstruction hodge cl)) ↔
      ∀ (W : VariedadeProjetivaLisa) (hW : W.n ≠ 0) (p : ℕ)
        (a : H2p (projectiveAnalytification W) p), (p ≤ 1 ∨ W.n ≤ p + 1) →
          ATK.L3Base.IsHodgeClass (hodge W p hW) a →
          ∃ z ∈ CiclosCodim W.X p, cl W p hW z = a := by
  constructor
  · intro h W hW p a hp ha
    obtain ⟨z,hz,hcl⟩ := h W trivial p a hp (by
      change ATK.L3Base.IsHodgeClass ((withZeroDimensionalConstruction hodge cl).hodge W p) a
      have he : (withZeroDimensionalConstruction hodge cl).hodge W p = hodge W p hW :=
        dif_neg hW
      rw [he]
      exact ha)
    exact ⟨z,hz,by simpa [withZeroDimensionalConstruction,hW] using hcl⟩
  · intro h W _ p a hp ha
    by_cases hW : W.n = 0
    · exact zeroDim_original_consumer hodge cl W hW p a
    · have hh : ATK.L3Base.IsHodgeClass (hodge W p hW) a := by
        change ATK.L3Base.IsHodgeClass ((withZeroDimensionalConstruction hodge cl).hodge W p) a at ha
        have he : (withZeroDimensionalConstruction hodge cl).hodge W p = hodge W p hW :=
          dif_neg hW
        rw [he] at ha
        exact ha
      obtain ⟨z,hz,hcl⟩ := h W hW p a hp hh
      exact ⟨z,hz,by simpa [withZeroDimensionalConstruction,hW] using hcl⟩

#print axioms zeroDimCycleMap_point
#print axioms knownCases_iff_positive_dim
#print axioms ringHom_etale_quasiFinite
#print axioms zeroDim_locallyQuasiFinite
#print axioms zeroDim_scheme_discrete
#print axioms zeroDim_scheme_finite
#print axioms zeroDim_allClosed
#print axioms zeroDim_allGeneric
#print axioms zeroDim_analytic_finite
#print axioms zeroDim_analytic_discrete
#print axioms zeroDimAssignment
#print axioms zeroDimAssignment_surjective
#print axioms zeroDimCycleMap
#print axioms zeroDimCycleMap_surjective
#print axioms zeroDim_positive_cohomology_zero
#print axioms zeroDimCycleClass
#print axioms withZeroDimensionalConstruction
#print axioms zeroDim_original_consumer
end ATK.HodgeZeroDimensional20261230
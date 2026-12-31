import ATK.BSDShaSubgroupJointIndex20261231
import ATK.BSDRefinedFiniteResidual20261230

/-! A single common arithmetic splitting field is an exact producer interface
to Sha finiteness and the original O7 refined coefficient consumer. All
splitting conditions are on actual Galois cocycles. The existence of such a
field is a genuine remaining global mathematical obligation, not assumed. -/
namespace ATK.BSDShaGlobalFieldRefinedConsumer
open Classical Field WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaSubgroupJointIndex
open ATK.BSDEllipticSelmerUnconditional ATK.FiniteTorsionLayers
open ATK.BSDRefinedFiniteResidual ATK.LEGIShaExponentReconstruction
open ATK.BSDShaLayerDimensions
open ATK.BSDInvariantes ATK.L4Base

def GlobalFieldRealized (E : WeierstrassCurve ℚ) (d : ℕ) : Prop :=
  SubgroupDegreeRealized E ⊤ d

theorem globalField_pos_annihilator (E : WeierstrassCurve ℚ) (d : ℕ)
    (h : GlobalFieldRealized E d) :
    0<d ∧ ∀ a : sha E, d • a=0 := by
  obtain ⟨L,hL,hdeg,hall⟩ := h
  letI := hL
  refine ⟨by rw [←hdeg]; exact Module.finrank_pos,?_⟩
  intro a
  obtain ⟨f,hf,hzero⟩ := hall a (by trivial)
  rw [←hdeg]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (ATK.BSDShaRelativeDegree.sha_order_dvd_splitting_degree E L a f hf 0
      (fun σ hσ => by simpa using hzero σ hσ))

/-- The constructed finite common field, when available, independently
kills every class and gives a Selmer-certified finite actual group. -/
theorem globalField_to_shaFinite (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (d : ℕ) (h : GlobalFieldRealized E d) : Finite (sha E) := by
  obtain ⟨hd,hkill⟩ := globalField_pos_annihilator E d h
  letI := finite_sha_layer E d hd
  exact Finite.of_injective (fun a : sha E => (⟨a,hkill a⟩ : layer (sha E) d))
    (fun _ _ he => congrArg Subtype.val he)

/-- Conversely a finite Sha has a true finite splitting extension with
degree ≤ its squared actual cardinal, using the cyclic-basis producer. -/
theorem shaFinite_to_globalField (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hf : Finite (sha E)) :
    ∃ d : ℕ, 0<d ∧ d≤(Nat.card (sha E))^2 ∧ GlobalFieldRealized E d := by
  letI := hf
  letI : Finite (⊤ : AddSubgroup (sha E)) := inferInstance
  obtain ⟨L,hL,hbound,hall⟩ :=
    ATK.BSDShaCyclicBasisSplitting.finite_subgroup_common_field_quadratic E ⊤
  letI := hL
  have hc : Nat.card (⊤ : AddSubgroup (sha E)) = Nat.card (sha E) := by
    let equiv : (⊤ : AddSubgroup (sha E)) ≃ sha E :=
      ⟨Subtype.val,fun x => ⟨x,by trivial⟩,fun _ => rfl,fun _ => rfl⟩
    exact Nat.card_congr equiv
  exact ⟨Module.finrank ℚ L,Module.finrank_pos,by rwa [hc] at hbound,⟨L,hL,rfl,hall⟩⟩

theorem shaFinite_iff_globalField (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Finite (sha E) ↔ ∃ d, GlobalFieldRealized E d := by
  constructor
  · intro hf
    obtain ⟨d,hd,hbound,hreal⟩ := shaFinite_to_globalField E hf
    exact ⟨d,hreal⟩
  · rintro ⟨d,hd⟩
    exact globalField_to_shaFinite E d hd

theorem globalField_exact_sha_card (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (d : ℕ) (h : GlobalFieldRealized E d) :
    Nat.card (sha E) =
      Nat.card (ATK.BSDEllipticSelmerQuotient.EllipticSelmer E d) /
      (d^(ATK.LigacaoBSD.postoMW E).toNat * Nat.card (layer E.toAffine.Point d)) := by
  obtain ⟨hd,hkill⟩ := globalField_pos_annihilator E d h
  rw [card_sha_eq_layer_of_annihilator E d hkill]
  exact sha_layer_cardinality E d hd

theorem globalField_zero_prime_residual (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (d : ℕ) (h : GlobalFieldRealized E d) :
    ∀ p : ℕ, p.Prime → imageRank (sha E) p (d.factorization p)=0 := by
  obtain ⟨hd,hkill⟩ := globalField_pos_annihilator E d h
  exact (sha_annihilator_iff_exact_zero_prime_residual E d hd).mp hkill

/-- Original coefficient equation evaluated at the actual common field
degree, not at an arbitrary chosen annihilator. -/
def GlobalFieldCoefficientGlobal : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ (Lc : LFunctionContinued E) (d : ℕ),
    GlobalFieldRealized E d ∧
    (coefLider Lc).re * (ordemTorsao E : ℝ)^2=finiteArithmeticProduct E d

theorem globalFieldCoefficient_to_finiteResidual :
    GlobalFieldCoefficientGlobal → ExactFiniteResidualCoefficientGlobal := by
  intro h E hE
  letI := hE
  obtain ⟨Lc,d,hd,hcoeff⟩ := h E hE
  exact ⟨Lc,d,(globalField_pos_annihilator E d hd).1,
    globalField_zero_prime_residual E d hd,hcoeff⟩

theorem finiteResidual_to_globalFieldCoefficient :
    ExactFiniteResidualCoefficientGlobal → GlobalFieldCoefficientGlobal := by
  intro h E hE
  letI := hE
  obtain ⟨Lc,M,hM,hzero,hcoeff⟩ := h E hE
  have hkill := (sha_annihilator_iff_exact_zero_prime_residual E M hM).mpr hzero
  letI := finite_sha_layer E M hM
  have hf : Finite (sha E) :=
    Finite.of_injective (fun a : sha E => (⟨a,hkill a⟩ : layer (sha E) M))
      (fun _ _ he => congrArg Subtype.val he)
  obtain ⟨d,hd,hbound,hreal⟩ := shaFinite_to_globalField E hf
  refine ⟨Lc,d,hreal,?_⟩
  rw [finiteArithmeticProduct_eq_original E d hd (globalField_zero_prime_residual E d hreal)]
  rwa [finiteArithmeticProduct_eq_original E M hM hzero] at hcoeff

/-- Exact unweakened consumer of the original refined equation. -/
theorem original_refined_consumer :
    ATK.Conditional.BSD.RefinedOpen modeloCompleto ↔ GlobalFieldCoefficientGlobal :=
  refinedOpen_iff_finite_residual.trans
    ⟨finiteResidual_to_globalFieldCoefficient, globalFieldCoefficient_to_finiteResidual⟩

set_option pp.fullNames true
#print axioms GlobalFieldRealized
#print axioms globalField_pos_annihilator
#print axioms globalField_to_shaFinite
#print axioms shaFinite_to_globalField
#print axioms shaFinite_iff_globalField
#print axioms globalField_exact_sha_card
#print axioms globalField_zero_prime_residual
#print axioms GlobalFieldCoefficientGlobal
#print axioms globalFieldCoefficient_to_finiteResidual
#print axioms finiteResidual_to_globalFieldCoefficient
#print axioms original_refined_consumer
end ATK.BSDShaGlobalFieldRefinedConsumer

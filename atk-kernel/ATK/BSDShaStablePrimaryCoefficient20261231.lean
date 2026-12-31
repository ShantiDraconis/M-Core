import ATK.BSDShaPrimaryJointIndexResidual20261231
import ATK.BSDRefinedFiniteResidual20261230

/-! Exact constitutive producer on independently attained prime-local
splitting indexes and the native finite Selmer quotient. No claim that
a stable tower or finite prime support always exists. -/
namespace ATK.BSDShaStablePrimaryCoefficient
set_option linter.style.haveILetI false
open Classical WeierstrassCurve
open scoped BigOperators
open ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base
open ATK.FiniteTorsionLayers ATK.BSDShaLayerDimensions
open ATK.BSDShaSubgroupJointIndex ATK.BSDShaPrimaryJointIndexResidual
open ATK.BSDShaJointIndexStabilization
open ATK.BSDEllipticSelmerUnconditional ATK.LEGIShaExponentReconstruction
open ATK.BSDRefinedFiniteResidual

theorem primary_index_pos (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p k : ℕ) (hp : p.Prime) : 0 < primaryJointIndex E p k := by
  letI := finite_sha_layer E (p^k) (pow_pos hp.pos k)
  exact subgroupIndex_pos E _

/-- An attained stable local index annihilates each element of every
prime-power layer, not just those in the stage at which it was attained. -/
theorem stable_index_annihilates_primary (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p K : ℕ) (hp : p.Prime)
    (hK : ∀ k ≥ K, primaryJointIndex E p k = primaryJointIndex E p K)
    (k : ℕ) (x : layer (sha E) (p^k)) :
    primaryJointIndex E p K • x.val = 0 := by
  let j := max K k
  have hd : p^k ∣ p^j := pow_dvd_pow p (le_max_right K k)
  have hj : p^j • x.val = 0 := by
    obtain ⟨q,hq⟩ := hd
    rw [hq, mul_nsmul, show p^k • x.val=0 from x.property, nsmul_zero]
  letI := finite_sha_layer E (p^j) (pow_pos hp.pos j)
  have hk := subgroupIndex_kills E (layer (sha E) (p^j)) x.val hj
  change primaryJointIndex E p j • x.val = 0 at hk
  rwa [hK j (le_max_left K k)] at hk

theorem stable_index_stage_independent (E : WeierstrassCurve ℚ)
    (p K L : ℕ)
    (hK : ∀ k≥K,primaryJointIndex E p k=primaryJointIndex E p K)
    (hL : ∀ k≥L,primaryJointIndex E p k=primaryJointIndex E p L) :
    primaryJointIndex E p K=primaryJointIndex E p L :=
  (hK (max K L) (le_max_left K L)).symm.trans (hL (max K L) (le_max_right K L))

theorem inactive_index_all_one (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p k : ℕ) (hp : p.Prime) (h : primaryJointIndex E p 1=1) :
    primaryJointIndex E p k=1 := by
  have hzero := (first_index_one_iff_rank_zero E p hp).mp h
  have hm : Antitone (imageRank (sha E) p) :=
    antitone_nat_of_succ_le (fun n => rank_antitone_step (sha E) p n hp (finite_sha_layer E p hp.pos))
  have hall (n : ℕ) : imageRank (sha E) p n=0 :=
    Nat.le_zero.mp ((hm (Nat.zero_le n)).trans hzero.le)
  have hc := card_layer_eq_pow_rank_sum (sha E) p k hp (finite_sha_layer E p hp.pos)
  simp only [hall,Finset.sum_const_zero,pow_zero] at hc
  letI := finite_sha_layer E (p^k) (pow_pos hp.pos k)
  have hd := subgroupIndex_dvd_square E (layer (sha E) (p^k))
  rw [hc,one_pow] at hd
  exact Nat.dvd_one.mp hd

/-- Exact valuation of a local stable index kills the native next-layer
residual. Coprime factors cannot masquerade as primary annihilation. -/
theorem stable_index_zero_residual (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p K : ℕ) (hp : p.Prime)
    (hK : ∀ k ≥ K, primaryJointIndex E p k = primaryJointIndex E p K) :
    imageRank (sha E) p ((primaryJointIndex E p K).factorization p) = 0 := by
  let J := primaryJointIndex E p K
  let e := J.factorization p
  let m := ordCompl[p] J
  have hJ := primary_index_pos E p K hp
  have hm : p.Coprime m := Nat.coprime_ordCompl hp hJ.ne'
  have hprod : p^e*m=J := Nat.ordProj_mul_ordCompl_eq_self J p
  apply (rank_zero_iff_residual_annihilation (sha E) p e hp
    (finite_sha_layer E p hp.pos)).mpr
  intro x
  have hpx : p • (p^e • x.val)=0 := by
    rw [←mul_nsmul,←pow_succ]
    exact x.property
  have hmx : m • (p^e • x.val)=0 := by
    rw [←mul_nsmul,hprod]
    exact stable_index_annihilates_primary E p K hp hK (e+1) x
  have hzero : p.gcd m • (p^e • x.val)=0 := gcd_nsmul_eq_zero.mpr ⟨hpx,hmx⟩
  rwa [hm.gcd_eq_one,one_nsmul] at hzero

/-- The product retains all attained degrees, no free global exponent. -/
noncomputable def attainedProduct (E : WeierstrassCurve ℚ)
    (S : Finset ℕ) (K : ℕ → ℕ) : ℕ := ∏ p ∈ S, primaryJointIndex E p (K p)

theorem attained_product_independent (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (S T : Finset ℕ) (hS : ∀ p∈S,p.Prime) (hT : ∀ p∈T,p.Prime)
    (houtS : ∀ p,p.Prime → p∉S → primaryJointIndex E p 1=1)
    (houtT : ∀ p,p.Prime → p∉T → primaryJointIndex E p 1=1)
    (K L : ℕ → ℕ)
    (hK : ∀ p∈S,∀ k≥K p,primaryJointIndex E p k=primaryJointIndex E p (K p))
    (hL : ∀ p∈T,∀ k≥L p,primaryJointIndex E p k=primaryJointIndex E p (L p)) :
    attainedProduct E S K=attainedProduct E T L := by
  unfold attainedProduct
  apply Finset.prod_congr_of_eq_on_inter
  · intro p hp hpt
    exact inactive_index_all_one E p (K p) (hS p hp) (houtT p (hS p hp) hpt)
  · intro p hp hps
    exact inactive_index_all_one E p (L p) (hT p hp) (houtS p (hT p hp) hps)
  · intro p hpS hpT
    exact stable_index_stage_independent E p (K p) (L p) (hK p hpS) (hL p hpT)

theorem attained_product_pos (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (S : Finset ℕ) (hS : ∀ p ∈ S,p.Prime) (K : ℕ → ℕ) :
    0 < attainedProduct E S K :=
  Finset.prod_pos fun p hp => primary_index_pos E p (K p) (hS p hp)

theorem attained_product_zero_residual (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (S : Finset ℕ) (hS : ∀ p ∈ S,p.Prime)
    (hout : ∀ p,p.Prime → p∉S → primaryJointIndex E p 1=1)
    (K : ℕ → ℕ)
    (hK : ∀ p∈S,∀ k≥K p,primaryJointIndex E p k=primaryJointIndex E p (K p)) :
    ∀ p,p.Prime → imageRank (sha E) p ((attainedProduct E S K).factorization p)=0 := by
  intro p hp
  let M := attainedProduct E S K
  have hM := attained_product_pos E S hS K
  have hm : Antitone (imageRank (sha E) p) :=
    antitone_nat_of_succ_le (fun k => rank_antitone_step (sha E) p k hp (finite_sha_layer E p hp.pos))
  by_cases hmem : p∈S
  · have hd : primaryJointIndex E p (K p) ∣ M :=
      Finset.dvd_prod_of_mem (fun q => primaryJointIndex E q (K q)) hmem
    have hle := (Nat.factorization_le_iff_dvd (primary_index_pos E p (K p) hp).ne' hM.ne').mpr hd p
    exact Nat.le_zero.mp ((hm hle).trans (stable_index_zero_residual E p (K p) hp (hK p hmem)).le)
  · exact Nat.le_zero.mp ((hm (Nat.zero_le _)).trans ((first_index_one_iff_rank_zero E p hp).mp (hout p hp hmem)).le)

theorem attained_product_annihilator (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (S : Finset ℕ) (hS : ∀ p ∈ S,p.Prime)
    (hout : ∀ p,p.Prime → p∉S → primaryJointIndex E p 1=1)
    (K : ℕ → ℕ)
    (hK : ∀ p∈S,∀ k≥K p,primaryJointIndex E p k=primaryJointIndex E p (K p)) :
    ∀ x : sha E, attainedProduct E S K • x = 0 :=
  (sha_annihilator_iff_exact_zero_prime_residual E _ (attained_product_pos E S hS K)).mpr
    (attained_product_zero_residual E S hS hout K hK)

/-- Native Kummer exact cardinality at a determined product of attained
arithmetic indexes, rather than a separately postulated annihilator. -/
theorem attained_product_sha_card (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (S : Finset ℕ) (hS : ∀ p ∈ S,p.Prime)
    (hout : ∀ p,p.Prime → p∉S → primaryJointIndex E p 1=1)
    (K : ℕ → ℕ)
    (hK : ∀ p∈S,∀ k≥K p,primaryJointIndex E p k=primaryJointIndex E p (K p)) :
    Nat.card (sha E) =
      Nat.card (ATK.BSDEllipticSelmerQuotient.EllipticSelmer E (attainedProduct E S K)) /
      ((attainedProduct E S K)^(ATK.LigacaoBSD.postoMW E).toNat *
       Nat.card (layer E.toAffine.Point (attainedProduct E S K))) := by
  rw [card_sha_eq_layer_of_annihilator E _ (attained_product_annihilator E S hS hout K hK)]
  exact sha_layer_cardinality E _ (attained_product_pos E S hS K)

/-- An exact native producer, with the independent coefficient identity
tested against the actual attained product of arithmetic degrees. -/
def StablePrimaryCoefficientGlobal : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ (Lc : LFunctionContinued E) (S : Finset ℕ) (K : ℕ → ℕ),
      (∀ p∈S,p.Prime) ∧
      (∀ p,p.Prime → p∉S → primaryJointIndex E p 1=1) ∧
      (∀ p∈S,∀ k≥K p,primaryJointIndex E p k=primaryJointIndex E p (K p)) ∧
      (coefLider Lc).re * (ordemTorsao E : ℝ)^2 = finiteArithmeticProduct E (attainedProduct E S K)

theorem stablePrimary_to_finiteResidual :
    StablePrimaryCoefficientGlobal → ExactFiniteResidualCoefficientGlobal := by
  intro h E hE
  letI := hE
  obtain ⟨Lc,S,K,hS,hout,hK,hcoeff⟩ := h E hE
  exact ⟨Lc,attainedProduct E S K,attained_product_pos E S hS K,
    attained_product_zero_residual E S hS hout K hK,hcoeff⟩

theorem finiteResidual_to_stablePrimary :
    ExactFiniteResidualCoefficientGlobal → StablePrimaryCoefficientGlobal := by
  intro h E hE
  letI := hE
  obtain ⟨Lc,M,hM,hzero,hcoeff⟩ := h E hE
  have hkill := (sha_annihilator_iff_exact_zero_prime_residual E M hM).mpr hzero
  letI := finite_sha_layer E M hM
  have hf : Finite (sha E) :=
    Finite.of_injective (fun a : sha E => (⟨a,hkill a⟩ : layer (sha E) M))
      (fun _ _ he => congrArg Subtype.val he)
  obtain ⟨S,hS,hout,hbound⟩ := shaFinite_to_primaryIndexResidual E hf
  have hs (p : ℕ) (hpS : p∈S) :
      ∃ K : ℕ, ∀ k≥K,primaryJointIndex E p k=primaryJointIndex E p K := by
    obtain ⟨B,hB⟩ := hbound p hpS
    exact bounded_primaryIndex_stabilizes E p (hS p hpS) B hB
  let K (p : ℕ) := if hp : p∈S then (hs p hp).choose else 0
  have hK (p : ℕ) (hp : p∈S) : ∀ k≥K p,primaryJointIndex E p k=primaryJointIndex E p (K p) := by
    simp only [K,dite_eq_left hp]
    exact (hs p hp).choose_spec
  refine ⟨Lc,S,K,hS,hout,hK,?_⟩
  rw [finiteArithmeticProduct_eq_original E _ (attained_product_pos E S hS K)
    (attained_product_zero_residual E S hS hout K hK)]
  rwa [finiteArithmeticProduct_eq_original E M hM hzero] at hcoeff

theorem original_refined_consumer :
    ATK.Conditional.BSD.RefinedOpen modeloCompleto ↔ StablePrimaryCoefficientGlobal :=
  refinedOpen_iff_finite_residual.trans
    ⟨finiteResidual_to_stablePrimary,stablePrimary_to_finiteResidual⟩

set_option pp.fullNames true
#print axioms primary_index_pos
#print axioms stable_index_annihilates_primary
#print axioms stable_index_stage_independent
#print axioms inactive_index_all_one
#print axioms stable_index_zero_residual
#print axioms attainedProduct
#print axioms attained_product_independent
#print axioms attained_product_pos
#print axioms attained_product_zero_residual
#print axioms attained_product_annihilator
#print axioms attained_product_sha_card
#print axioms StablePrimaryCoefficientGlobal
#print axioms stablePrimary_to_finiteResidual
#print axioms finiteResidual_to_stablePrimary
#print axioms original_refined_consumer
end ATK.BSDShaStablePrimaryCoefficient

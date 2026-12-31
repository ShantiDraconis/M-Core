import ATK.BSDSelmerPrimeArithmetic20261231
import ATK.BSDShaStablePrimaryCoefficient20261231
import ATK.BSDNativeFunctionalParity539
import ATK.BSDRankUnconditionalBridge

/-! Rank-local constitution: one finite prime-power Selmer step and a
single independently stable local splitting index suffice to construct
the genuine rank witness. This deliberately avoids requiring global Sha
finiteness or the refined coefficient to prove rank. -/
namespace ATK.BSDSelmerLocalPrimeRank541
open Classical WeierstrassCurve Filter Topology
open ATK.LigacaoBSD ATK.L4Base ATK.BSDRefinada
open ATK.BSDEllipticSelmerQuotient ATK.BSDEllipticSelmerUnconditional
open ATK.BSDShaLayerDimensions ATK.BSDSelmerPrimeArithmetic ATK.BSDShaPrimaryStructure
open ATK.FiniteTorsionLayers ATK.LEGIShaExponentReconstruction
open ATK.BSDShaPrimaryJointIndexResidual ATK.BSDShaStablePrimaryCoefficient
open ATK.BSDNativeFunctionalParity539
set_option linter.style.haveILetI false

/-- The actual finite Selmer count within the prime-power tower. -/
noncomputable def SC (E : WeierstrassCurve ℚ) (p k : ℕ) :=
  Nat.card (EllipticSelmer E (p^k))

/-- Exact sum of free rank and primary Sha residual obtained without
subtracting or guessing either term. Rational torsion contribution stays
explicit. -/
theorem strict_step_upper_budget (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p k a : ℕ) (hp : p.Prime)
    (hhi : SC E p (k+1) <
      SC E p k * p^(a+imageRank E.toAffine.Point p k+1)) :
    (postoMW E).toNat + imageRank (sha E) p k ≤ a := by
  letI := finite_elliptic_selmer E (p^k) (pow_pos hp.pos k)
  have hpos : 0<SC E p k := Nat.card_pos
  change Nat.card (EllipticSelmer E (p^(k+1))) <
    Nat.card (EllipticSelmer E (p^k)) * p^(a+imageRank E.toAffine.Point p k+1) at hhi
  rw [selmer_prime_power_step E p k hp] at hhi
  have hpow := (Nat.mul_lt_mul_left hpos).mp hhi
  have he := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow
  omega

theorem strict_step_interval_budget (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p k a : ℕ) (hp : p.Prime)
    (hlo : SC E p k * p^(a+imageRank E.toAffine.Point p k) ≤ SC E p (k+1))
    (hhi : SC E p (k+1) <
      SC E p k * p^(a+imageRank E.toAffine.Point p k+1)) :
    (postoMW E).toNat + imageRank (sha E) p k = a := by
  have hu := strict_step_upper_budget E p k a hp hhi
  letI := finite_elliptic_selmer E (p^k) (pow_pos hp.pos k)
  have hpos : 0<SC E p k := Nat.card_pos
  change Nat.card (EllipticSelmer E (p^k)) * p^(a+imageRank E.toAffine.Point p k) ≤
    Nat.card (EllipticSelmer E (p^(k+1))) at hlo
  rw [selmer_prime_power_step E p k hp] at hlo
  have hpow := Nat.le_of_mul_le_mul_left hlo hpos
  have hl := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow
  omega

/-- A strict rank-zero budget kills BOTH actual free rank and the current
primary Sha residual. No Sha stability, support or refined identity. -/
theorem zero_budget_kills_rank_and_residual (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p k : ℕ) (hp : p.Prime)
    (hhi : SC E p (k+1) <
      SC E p k * p^(imageRank E.toAffine.Point p k+1)) :
    (postoMW E).toNat=0 ∧ imageRank (sha E) p k=0 := by
  have h := strict_step_upper_budget E p k 0 hp (by simpa using hhi)
  omega

/-- First-rank budget exposes precisely the two remaining arithmetic
branches, rather than automatically mistaking an odd Selmer count for
positive free rank. -/
theorem one_budget_exact_branches (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p k : ℕ) (hp : p.Prime)
    (hlo : SC E p k * p^(1+imageRank E.toAffine.Point p k) ≤ SC E p (k+1))
    (hhi : SC E p (k+1) <
      SC E p k * p^(1+imageRank E.toAffine.Point p k+1)) :
    ((postoMW E).toNat=1 ∧ imageRank (sha E) p k=0) ∨
      ((postoMW E).toNat=0 ∧ imageRank (sha E) p k=1) := by
  have h := strict_step_interval_budget E p k 1 hp hlo hhi
  omega

/-- Exact square-cardinality test for the native finite image layer.
This is strictly a local arithmetic certificate; no assertion that a
global pairing automatically passes this test. -/
theorem image_card_square_iff_even_rank (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p k : ℕ) (hp : p.Prime) :
    (∃ m : ℕ,Nat.card (imageLayer (sha E) p k)=m^2) ↔
      Even (imageRank (sha E) p k) := by
  rw [card_image_pow_rank (sha E) p k hp (finite_sha_layer E p hp.pos)]
  constructor
  · rintro ⟨m,hm⟩
    have hh := congrArg (fun n : ℕ => n.factorization p) hm
    rw [Nat.factorization_pow_self hp,Nat.factorization_pow] at hh
    simp only [Finsupp.smul_apply,nsmul_eq_mul] at hh
    exact ⟨m.factorization p,by omega⟩
  · rintro ⟨m,hm⟩
    refine ⟨p^m,?_⟩
    rw [hm,pow_add,pow_two]

/-- Independent EVEN primary Sha dimension excludes the false rank-zero
branch of a first-rank budget. Evenness is an explicit true mathematical
obligation, not inferred from the existence of a pairing. -/
theorem rank_one_budget_of_even_residual (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p k : ℕ) (hp : p.Prime)
    (hlo : SC E p k * p^(1+imageRank E.toAffine.Point p k) ≤ SC E p (k+1))
    (hhi : SC E p (k+1) <
      SC E p k * p^(1+imageRank E.toAffine.Point p k+1))
    (heven : Even (imageRank (sha E) p k)) :
    (postoMW E).toNat=1 ∧ imageRank (sha E) p k=0 := by
  rcases one_budget_exact_branches E p k hp hlo hhi with h|⟨_,hs⟩
  · exact h
  · rw [hs] at heven
    exact False.elim (by simpa using heven)

/-- Actual rank-zero producer, with analyticity and central nonvanishing,
using only one finite step. -/
theorem rank_zero_from_one_step (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Lc : LFunctionContinued E) (p k : ℕ) (hp : p.Prime)
    (hL : Lc.L 1≠0)
    (hhi : SC E p (k+1) <
      SC E p k * p^(imageRank E.toAffine.Point p k+1)) : BSDConjecture E := by
  have hr := (zero_budget_kills_rank_and_residual E p k hp hhi).1
  have hM := ATK.MordellWeilGeral.mordellWeil E inferInstance
  have hMW : rank E=0 :=
    (ENat.natCast_toNat hM).symm.trans (congrArg (fun n : ℕ => (n : ℕ∞)) hr)
  have hA : Lc.analyticRank=0 :=
    (Lc.entire.analyticAt 1).analyticOrderAt_eq_zero.mpr hL
  exact ⟨Lc,hA.trans hMW.symm⟩

/-- Actual rank-one producer based on one independent even-dimensional
primary layer, negative functional reflection and actual nonzero derivative.
Does not invoke global finiteness or Birch–Swinnerton-Dyer. -/
theorem rank_one_from_one_step (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Lc : LFunctionContinued E) (p k : ℕ) (hp : p.Prime)
    (hlo : SC E p k * p^(1+imageRank E.toAffine.Point p k) ≤ SC E p (k+1))
    (hhi : SC E p (k+1) <
      SC E p k * p^(1+imageRank E.toAffine.Point p k+1))
    (heven : Even (imageRank (sha E) p k))
    (w : ℂ → ℂ) (hw1 : w 1=1)
    (href : ∀ᶠ s in 𝓝 (1:ℂ),Lc.L s=(-1:ℂ)*w s*Lc.L (2-s))
    (hder : deriv Lc.L 1≠0) : BSDConjecture E := by
  have hr := (rank_one_budget_of_even_residual E p k hp hlo hhi heven).1
  have hM := ATK.MordellWeilGeral.mordellWeil E inferInstance
  have hMW : rank E=1 :=
    (ENat.natCast_toNat hM).symm.trans (congrArg (fun n : ℕ => (n : ℕ∞)) hr)
  have hA : Lc.analyticRank=1 :=
    (Lc.entire.analyticAt 1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (native_root_minus_zero Lc w hw1 href) hder
  exact ⟨Lc,hA.trans hMW.symm⟩

/-- Square cardinality is a directly checkable substitute for the
even-residual input of the one-step rank-one producer. -/
theorem rank_one_from_one_step_square (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Lc : LFunctionContinued E) (p k : ℕ) (hp : p.Prime)
    (hlo : SC E p k * p^(1+imageRank E.toAffine.Point p k) ≤ SC E p (k+1))
    (hhi : SC E p (k+1) <
      SC E p k * p^(1+imageRank E.toAffine.Point p k+1))
    (hsquare : ∃ m : ℕ,Nat.card (imageLayer (sha E) p k)=m^2)
    (w : ℂ → ℂ) (hw1 : w 1=1)
    (href : ∀ᶠ s in 𝓝 (1:ℂ),Lc.L s=(-1:ℂ)*w s*Lc.L (2-s))
    (hder : deriv Lc.L 1≠0) : BSDConjecture E :=
  rank_one_from_one_step E Lc p k hp hlo hhi
    ((image_card_square_iff_even_rank E p k hp).mp hsquare) w hw1 href hder

/-- One-sided raw finite Selmer bounds at every exact valuation of M
simultaneously produce rank zero and finiteness of actual Sha, rather than
assuming either result. The prime-to-M checks are included. -/
theorem rank_zero_and_sha_finite_from_bounds (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Lc : LFunctionContinued E) (M : ℕ) (hM : 0<M) (hL : Lc.L 1≠0)
    (hbound : ∀ p : ℕ,p.Prime →
      SC E p (M.factorization p+1) <
        SC E p (M.factorization p)*p^(imageRank E.toAffine.Point p (M.factorization p)+1)) :
    BSDConjecture E ∧ Finite (sha E) := by
  have hRank := rank_zero_from_one_step E Lc 2 (M.factorization 2)
    Nat.prime_two hL (hbound 2 Nat.prime_two)
  have hkill := (sha_annihilator_iff_exact_zero_prime_residual E M hM).mpr
    (fun p hp => (zero_budget_kills_rank_and_residual E p (M.factorization p) hp (hbound p hp)).2)
  letI := finite_sha_layer E M hM
  exact ⟨hRank,Finite.of_injective (fun x : sha E => (⟨x,hkill x⟩ : layer (sha E) M))
    (fun _ _ he => congrArg Subtype.val he)⟩

/-- A single independent even-dimensional image layer selects rank one;
the full family of one-sided raw Selmer bounds then kills all residuals,
producing Sha finiteness. Neither rank nor Sha finiteness is assumed. -/
theorem rank_one_and_sha_finite_from_bounds (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Lc : LFunctionContinued E) (M q : ℕ) (hM : 0<M) (hq : q.Prime)
    (hlo : SC E q (M.factorization q)*
        q^(1+imageRank E.toAffine.Point q (M.factorization q)) ≤
      SC E q (M.factorization q+1))
    (heven : Even (imageRank (sha E) q (M.factorization q)))
    (hbound : ∀ p : ℕ,p.Prime →
      SC E p (M.factorization p+1) <
        SC E p (M.factorization p)*p^(1+imageRank E.toAffine.Point p (M.factorization p)+1))
    (w : ℂ → ℂ) (hw1 : w 1=1)
    (href : ∀ᶠ s in 𝓝 (1:ℂ),Lc.L s=(-1:ℂ)*w s*Lc.L (2-s))
    (hder : deriv Lc.L 1≠0) :
    BSDConjecture E ∧ Finite (sha E) := by
  have hr := (rank_one_budget_of_even_residual E q (M.factorization q) hq
    hlo (hbound q hq) heven).1
  have hRank := rank_one_from_one_step E Lc q (M.factorization q) hq
    hlo (hbound q hq) heven w hw1 href hder
  have hkill := (sha_annihilator_iff_exact_zero_prime_residual E M hM).mpr (by
    intro p hp
    have hb := strict_step_upper_budget E p (M.factorization p) 1 hp (hbound p hp)
    omega)
  letI := finite_sha_layer E M hM
  exact ⟨hRank,Finite.of_injective (fun x : sha E => (⟨x,hkill x⟩ : layer (sha E) M))
    (fun _ _ he => congrArg Subtype.val he)⟩

/-- Canonical local stage determined from the attained index. This is not
an arbitrary rank parameter, and no support over other primes is needed. -/
noncomputable def localStage (E : WeierstrassCurve ℚ) (p K : ℕ) :=
  (primaryJointIndex E p K).factorization p

theorem localStage_independent (E : WeierstrassCurve ℚ) (p K L : ℕ)
    (hK : ∀ k≥K,primaryJointIndex E p k=primaryJointIndex E p K)
    (hL : ∀ k≥L,primaryJointIndex E p k=primaryJointIndex E p L) :
    localStage E p K=localStage E p L :=
  congrArg (fun n : ℕ => n.factorization p) (stable_index_stage_independent E p K L hK hL)

theorem stable_stage_tail_residual (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p K k : ℕ) (hp : p.Prime)
    (hK : ∀ j≥K,primaryJointIndex E p j=primaryJointIndex E p K)
    (hk : localStage E p K≤k) : imageRank (sha E) p k=0 := by
  have hzero : imageRank (sha E) p (localStage E p K)=0 :=
    stable_index_zero_residual E p K hp hK
  have hm : Antitone (imageRank (sha E) p) :=
    antitone_nat_of_succ_le (fun j => rank_antitone_step (sha E) p j hp (finite_sha_layer E p hp.pos))
  exact Nat.le_zero.mp ((hm hk).trans hzero.le)

theorem rank_from_stable_local_step (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p K a : ℕ) (hp : p.Prime)
    (hK : ∀ k≥K,primaryJointIndex E p k=primaryJointIndex E p K)
    (hlo : SC E p (localStage E p K)*
        p^(a+imageRank E.toAffine.Point p (localStage E p K)) ≤
      SC E p (localStage E p K+1))
    (hhi : SC E p (localStage E p K+1) <
      SC E p (localStage E p K)*
        p^(a+imageRank E.toAffine.Point p (localStage E p K)+1)) :
    (postoMW E).toNat=a := by
  have hs : imageRank (sha E) p (localStage E p K)=0 :=
    stable_index_zero_residual E p K hp hK
  have h := strict_step_interval_budget E p (localStage E p K) a hp hlo hhi
  omega

/-- Concrete arbitrary-rank producer from one prime's independently
stable splitting index and one measured finite Selmer interval.
No global Sha or refined leading coefficient premises. -/
theorem native_rank_from_stable_local_step (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Lc : LFunctionContinued E) (p K : ℕ) (hp : p.Prime)
    (hK : ∀ k≥K,primaryJointIndex E p k=primaryJointIndex E p K)
    (hlo : SC E p (localStage E p K)*
        p^(Lc.analyticRank.toNat+imageRank E.toAffine.Point p (localStage E p K)) ≤
      SC E p (localStage E p K+1))
    (hhi : SC E p (localStage E p K+1) <
      SC E p (localStage E p K)*
        p^(Lc.analyticRank.toNat+imageRank E.toAffine.Point p (localStage E p K)+1)) :
    BSDConjecture E := by
  have hr := rank_from_stable_local_step E p K _ hp hK hlo hhi
  have hM := ATK.MordellWeilGeral.mordellWeil E inferInstance
  have hA : Lc.analyticRank≠⊤ :=
    ATK.BSDContinuationBound.finite_order_of_continuation Lc.continuacao
  have h := congrArg (fun n : ℕ => (n : ℕ∞)) hr
  change ((postoMW E).toNat:ℕ∞) = (Lc.analyticRank.toNat:ℕ∞) at h
  rw [ENat.natCast_toNat hM,ENat.natCast_toNat hA] at h
  exact ⟨Lc,h.symm⟩

/-- Genuine root-plus-one functional reflection transports parity
all the way to actual arithmetic rank using the local Selmer certificate,
without assuming BSD or a global Sha witness. -/
theorem arithmetic_even_from_positive_reflection_local_step
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Lc : LFunctionContinued E) (p K : ℕ) (hp : p.Prime)
    (hK : ∀ k≥K,primaryJointIndex E p k=primaryJointIndex E p K)
    (hlo : SC E p (localStage E p K)*
        p^(Lc.analyticRank.toNat+imageRank E.toAffine.Point p (localStage E p K)) ≤
      SC E p (localStage E p K+1))
    (hhi : SC E p (localStage E p K+1) <
      SC E p (localStage E p K)*
        p^(Lc.analyticRank.toNat+imageRank E.toAffine.Point p (localStage E p K)+1))
    (w : ℂ→ℂ) (hw : ContinuousAt w 1) (hw1 : w 1=1)
    (href : ∀ᶠ s in 𝓝 (1:ℂ),Lc.L s=w s*Lc.L (2-s)) :
    Even (postoMW E).toNat := by
  rw [rank_from_stable_local_step E p K _ hp hK hlo hhi]
  exact native_root_plus_even Lc w hw hw1 href

theorem arithmetic_odd_from_negative_reflection_local_step
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Lc : LFunctionContinued E) (p K : ℕ) (hp : p.Prime)
    (hK : ∀ k≥K,primaryJointIndex E p k=primaryJointIndex E p K)
    (hlo : SC E p (localStage E p K)*
        p^(Lc.analyticRank.toNat+imageRank E.toAffine.Point p (localStage E p K)) ≤
      SC E p (localStage E p K+1))
    (hhi : SC E p (localStage E p K+1) <
      SC E p (localStage E p K)*
        p^(Lc.analyticRank.toNat+imageRank E.toAffine.Point p (localStage E p K)+1))
    (w : ℂ→ℂ) (hw : ContinuousAt w 1) (hw1 : w 1=1)
    (href : ∀ᶠ s in 𝓝 (1:ℂ),Lc.L s=(-1:ℂ)*w s*Lc.L (2-s)) :
    Odd (postoMW E).toNat ∧ Lc.L 1=0 := by
  refine ⟨?_,native_root_minus_zero Lc w hw1 href⟩
  rw [rank_from_stable_local_step E p K _ hp hK hlo hhi]
  exact native_root_minus_odd Lc w hw hw1 href

/-- Each curve needs just one local prime witness for rank. The rank
route no longer waits for the global finite Sha producer. -/
def LocalPrimeRankProducer : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ (Lc : LFunctionContinued E) (p K : ℕ),
      p.Prime ∧
      (∀ k≥K,primaryJointIndex E p k=primaryJointIndex E p K) ∧
      (let k := localStage E p K
       SC E p k * p^(Lc.analyticRank.toNat+imageRank E.toAffine.Point p k)
         ≤ SC E p (k+1)) ∧
      (let k := localStage E p K
       SC E p (k+1) < SC E p k * p^(Lc.analyticRank.toNat+imageRank E.toAffine.Point p k+1))

theorem original_rank_consumer (h : LocalPrimeRankProducer) : ClayBSD := by
  apply clayBSD_iff.mpr
  intro E hE
  letI := hE
  obtain ⟨Lc,p,K,hp,hK,hlo,hhi⟩ := h E hE
  exact native_rank_from_stable_local_step E Lc p K hp hK hlo hhi

/-- Original low-rank bridge and high-rank producer fed by rank-local
data, independently of O7. -/
theorem original_B6_O6 (h : LocalPrimeRankProducer) :
    ATK.Conditional.BSD.GrossZagierKolyvagin modeloCompleto ∧
      ATK.Conditional.BSD.RankOpen modeloCompleto :=
  ATK.BSDRankUnconditionalBridge.clay_rank_iff_w06_w07.mp (original_rank_consumer h)

/-- Separate rank and refined pipelines: any genuine stable primary
coefficient producer can be combined without imposing it as rank input. -/
theorem original_BSD_consumer (hRank : LocalPrimeRankProducer)
    (hRefined : StablePrimaryCoefficientGlobal) :
    ATK.Conditional.BSD.BSDFull modeloCompleto := by
  obtain ⟨hB6,hO6⟩ := original_B6_O6 hRank
  exact ATK.Conditional.BSD.bsd_conditional hB6 hO6
    (ATK.BSDShaStablePrimaryCoefficient.original_refined_consumer.mpr hRefined)

set_option pp.fullNames true
#print axioms SC
#print axioms strict_step_upper_budget
#print axioms strict_step_interval_budget
#print axioms zero_budget_kills_rank_and_residual
#print axioms one_budget_exact_branches
#print axioms image_card_square_iff_even_rank
#print axioms rank_one_budget_of_even_residual
#print axioms rank_zero_from_one_step
#print axioms rank_one_from_one_step
#print axioms rank_one_from_one_step_square
#print axioms rank_zero_and_sha_finite_from_bounds
#print axioms rank_one_and_sha_finite_from_bounds
#print axioms localStage
#print axioms localStage_independent
#print axioms stable_stage_tail_residual
#print axioms rank_from_stable_local_step
#print axioms native_rank_from_stable_local_step
#print axioms arithmetic_even_from_positive_reflection_local_step
#print axioms arithmetic_odd_from_negative_reflection_local_step
#print axioms LocalPrimeRankProducer
#print axioms original_rank_consumer
#print axioms original_B6_O6
#print axioms original_BSD_consumer
end ATK.BSDSelmerLocalPrimeRank541

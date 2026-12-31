import ATK.BSDShaGlobalObstruction20261231
import ATK.BSDRefinedFiniteResidual20261230
import ATK.BSDEllipticSelmerUnconditional20261230

open Classical WeierstrassCurve
open scoped BigOperators
namespace ATK.BSDSelmerPrimeArithmetic

open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient
open ATK.BSDEllipticSelmerUnconditional ATK.BSDEllipticSelmerCardinality
open ATK.BSDMordellWeilQuotientCardinality ATK.BSDEllipticSelmerCardinalityFormula
open ATK.FiniteTorsionLayers ATK.BSDShaLayerDimensions
open ATK.BSDShaPrimaryStructure ATK.LEGIShaExactPrimeSpectrum
open ATK.LigacaoBSD

/-- Exact raw arithmetic Selmer cardinal, without division or cancellation of
torsion. The underlying group is the original elliptic Selmer quotient. -/
theorem selmer_raw_card (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0 < n) :
    Nat.card (EllipticSelmer E n) =
      n ^ (postoMW E).toNat * Nat.card (layer E.toAffine.Point n) *
        Nat.card (layer (sha E) n) := by
  letI := finite_elliptic_selmer E n hn
  have h := selmer_cardinality_product E n hn
  change Nat.card (EllipticSelmer E n) =
      Nat.card (E.toAffine.Point ⧸ (nsmulAddMonoidHom (α:=E.toAffine.Point) n).range) *
      Nat.card (layer (sha E) n) at h
  rwa [mw_quotient_cardinality E hn] at h

/-- Exact multiplicative reconstruction on coprime moduli using the actual
Mordell–Weil and Sha layers, not multiplicative Selmer for G_m. -/
theorem selmer_card_coprime_mul (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a b : ℕ) (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) :
    Nat.card (EllipticSelmer E (a*b)) =
      Nat.card (EllipticSelmer E a) * Nat.card (EllipticSelmer E b) := by
  rw [selmer_raw_card E _ (Nat.mul_pos ha hb),selmer_raw_card E a ha,
    selmer_raw_card E b hb,mul_pow,
    card_coprime_layer_mul E.toAffine.Point a b hc,
    card_coprime_layer_mul (sha E) a b hc]
  ac_rfl

/-- Reconstruction of the full elliptic Selmer cardinal from the finitely
many actual primary Selmer groups on the prime-factorization support of n. -/
theorem selmer_card_prime_product (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) :
    Nat.card (EllipticSelmer E n) = ∏ p ∈ n.factorization.support,
      Nat.card (EllipticSelmer E (p^(n.factorization p))) := by
  rw [selmer_raw_card E n hn,
    exact_layer_prime_spectrum E.toAffine.Point n hn,
    exact_layer_prime_spectrum (sha E) n hn]
  have hprod : (∏ p ∈ n.factorization.support, p^(n.factorization p))=n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _ = (∏ p ∈ n.factorization.support, (p^(n.factorization p))^(postoMW E).toNat) *
      (∏ p ∈ n.factorization.support, Nat.card (layer E.toAffine.Point (p^(n.factorization p)))) *
      (∏ p ∈ n.factorization.support, Nat.card (layer (sha E) (p^(n.factorization p)))) := by
        rw [Finset.prod_pow,hprod]
    _ = _ := by
      rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
      exact (selmer_raw_card E _ (pow_pos hpr.pos _)).symm

/-- Every prime-power Selmer cardinal has an exact integer exponent: it
records the free rank and both independent sequences of primary layers. -/
theorem selmer_prime_power_card (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p n : ℕ) (hp : p.Prime) :
    Nat.card (EllipticSelmer E (p^n)) =
      p^(n * (postoMW E).toNat +
         (∑ k ∈ Finset.range n, imageRank E.toAffine.Point p k) +
         (∑ k ∈ Finset.range n, imageRank (sha E) p k)) := by
  have ht : Nat.card (layer E.toAffine.Point (p^n)) =
      p^(∑ k ∈ Finset.range n, imageRank E.toAffine.Point p k) :=
    card_layer_eq_pow_rank_sum E.toAffine.Point p n hp (rational_torsion_layer_finite E hp.pos)
  have hs : Nat.card (layer (sha E) (p^n)) =
      p^(∑ k ∈ Finset.range n, imageRank (sha E) p k) :=
    card_layer_eq_pow_rank_sum (sha E) p n hp (finite_sha_layer E p hp.pos)
  rw [selmer_raw_card E _ (pow_pos hp.pos _), ht, hs, ←pow_mul, ←pow_add, ←pow_add]

/-- Successive cardinal ratios require no assumption of Sha finiteness;
the free, rational-torsion and Sha contributions are distinct. -/
theorem selmer_prime_power_step (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p n : ℕ) (hp : p.Prime) :
    Nat.card (EllipticSelmer E (p^(n+1))) =
      Nat.card (EllipticSelmer E (p^n)) *
        p^((postoMW E).toNat + imageRank E.toAffine.Point p n + imageRank (sha E) p n) := by
  rw [selmer_prime_power_card E p (n+1) hp,selmer_prime_power_card E p n hp,
    Finset.sum_range_succ, Finset.sum_range_succ, Nat.succ_mul, ←pow_add]
  congr 1
  omega

/-- Raw Selmer exponent after subtracting free rank and known torsion detects
the actual Sha layer, with no cancellation of a possibly zero denominator. -/
theorem selmer_step_minimal_iff (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p n : ℕ) (hp : p.Prime) :
    (Nat.card (EllipticSelmer E (p^(n+1))) =
      Nat.card (EllipticSelmer E (p^n)) *
        p^((postoMW E).toNat + imageRank E.toAffine.Point p n)) ↔
      imageRank (sha E) p n = 0 := by
  rw [selmer_prime_power_step E p n hp]
  constructor
  · intro h
    letI := finite_elliptic_selmer E (p^n) (pow_pos hp.pos _)
    have hpos : 0 < Nat.card (EllipticSelmer E (p^n)) := Nat.card_pos
    have hh := Nat.mul_left_cancel hpos h
    have he := (Nat.pow_right_injective hp.two_le) hh
    omega
  · intro hz
    rw [hz,add_zero]

/-- One-sided estimates suffice: the lower bound at the baseline rate
is automatic, so an independently established upper bound kills the exact
Sha residual. This is useful for an analytic or Euler-system attack. -/
theorem selmer_step_upper_bound_iff (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p n : ℕ) (hp : p.Prime) :
    (Nat.card (EllipticSelmer E (p^(n+1))) ≤
      Nat.card (EllipticSelmer E (p^n)) *
        p^((postoMW E).toNat + imageRank E.toAffine.Point p n)) ↔
      imageRank (sha E) p n = 0 := by
  constructor
  · intro h
    apply (selmer_step_minimal_iff E p n hp).mp
    apply Nat.le_antisymm h
    rw [selmer_prime_power_step E p n hp]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_iff_right hp.one_lt).mpr (Nat.le_add_right _ _))
  · intro hz
    exact ((selmer_step_minimal_iff E p n hp).mpr hz).le

open ATK.BSDInvariantes ATK.LEGIShaExponentReconstruction

/-- Primes not dividing the independently finite rational torsion cardinal
are excluded from the rational-torsion sequence, at every depth. -/
theorem rational_torsion_rank_zero (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p k : ℕ) (hp : p.Prime) (hpd : ¬ p ∣ ordemTorsao E) :
    imageRank E.toAffine.Point p k = 0 := by
  have hf := rational_torsion_layer_finite E hp.pos
  have hz : imageRank E.toAffine.Point p 0 = 0 := by
    apply (rank_zero_iff_residual_annihilation E.toAffine.Point p 0 hp hf).mpr
    intro x
    have hx0 : p^(0+1) • x.val = 0 := x.property
    have hx : p • x.val = 0 := by simpa only [zero_add, pow_one] using hx0
    have ht : x.val ∈ AddCommGroup.torsion E.toAffine.Point := by
      rw [AddCommGroup.mem_torsion]
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p,hp.pos,hx⟩
    letI := WeierstrassCurve.Affine.finite_torsion (W := E.toAffine)
    let y : AddCommGroup.torsion E.toAffine.Point := ⟨x.val, ht⟩
    have hkill : ordemTorsao E • x.val = 0 := by
      have hy : Nat.card (AddCommGroup.torsion E.toAffine.Point) • y = 0 := card_nsmul_eq_zero'
      exact congrArg Subtype.val hy
    have hcop : p.Coprime (ordemTorsao E) := (hp.coprime_iff_not_dvd).mpr hpd
    have hg : p.gcd (ordemTorsao E) • x.val = 0 := gcd_nsmul_eq_zero.mpr ⟨hx,hkill⟩
    rw [hcop.gcd_eq_one,one_nsmul] at hg
    have hh : p^0 • x.val = 0 := by rw [hg,nsmul_zero]
    exact hh
  have hanti : Antitone (imageRank E.toAffine.Point p) :=
    antitone_nat_of_succ_le (fun n => rank_antitone_step E.toAffine.Point p n hp hf)
  exact Nat.le_zero.mp ((hanti (Nat.zero_le _)).trans hz.le)

/-- Outside the actual finite rational torsion support, raw Selmer
growth at its minimal free-rank rate precisely detects a vanishing Sha layer. -/
theorem selmer_step_free_rank_iff (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p n : ℕ) (hp : p.Prime) (hpd : ¬ p ∣ ordemTorsao E) :
    (Nat.card (EllipticSelmer E (p^(n+1))) =
      Nat.card (EllipticSelmer E (p^n)) * p^(postoMW E).toNat) ↔
      imageRank (sha E) p n = 0 := by
  simpa only [rational_torsion_rank_zero E p n hp hpd,add_zero] using
    selmer_step_minimal_iff E p n hp

/-- Concrete primitive arithmetic certificate: inspect raw Selmer counts at
the exact prime valuations of M, including zero valuations, to produce M as
a positive annihilator of the original group Sha. The equality remains a
genuine independent arithmetic obligation, not an assumption of finiteness. -/
theorem sha_annihilator_from_selmer_steps (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (M : ℕ) (hM : 0<M)
    (h : ∀ p : ℕ, p.Prime →
      Nat.card (EllipticSelmer E (p^(M.factorization p+1))) =
        Nat.card (EllipticSelmer E (p^(M.factorization p))) *
          p^((postoMW E).toNat + imageRank E.toAffine.Point p (M.factorization p))) :
    ∀ x : sha E, M • x=0 :=
  (sha_annihilator_iff_exact_zero_prime_residual E M hM).mpr
    (fun p hp => (selmer_step_minimal_iff E p (M.factorization p) hp).mp (h p hp))

/-- The original arithmetic group is finite if a candidate positive M
passes one-sided raw Selmer bounds at all prime valuations, with explicit
prime-to-M checks. No hypothesis of finite Sha is required by the consumer. -/
theorem sha_finite_from_selmer_step_bounds (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (M : ℕ) (hM : 0<M)
    (h : ∀ p : ℕ, p.Prime →
      Nat.card (EllipticSelmer E (p^(M.factorization p+1))) ≤
        Nat.card (EllipticSelmer E (p^(M.factorization p))) *
          p^((postoMW E).toNat + imageRank E.toAffine.Point p (M.factorization p))) :
    Finite (sha E) := by
  have hkill : ∀ x : sha E, M • x=0 :=
    (sha_annihilator_iff_exact_zero_prime_residual E M hM).mpr
      (fun p hp => (selmer_step_upper_bound_iff E p (M.factorization p) hp).mp (h p hp))
  letI := finite_sha_layer E M hM
  exact Finite.of_injective (fun x : sha E => (⟨x,hkill x⟩ : layer (sha E) M))
    (fun _ _ hxy => congrArg Subtype.val hxy)

open ATK.BSDRefinedFiniteResidual ATK.BSDRefinedFiniteForced ATK.L4Base

/-- Replay the original O7 consumer; the independent refined analytic
coefficient equation still has to be supplied, along with the one-sided
Selmer bounds. The original terminal model is unchanged. -/
theorem original_refined_consumer_of_selmer_step_bounds
    (h : ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      ∃ (Lc : LFunctionContinued E) (M : ℕ),
        0<M ∧
        (∀ p : ℕ, p.Prime →
          Nat.card (EllipticSelmer E (p^(M.factorization p+1))) ≤
            Nat.card (EllipticSelmer E (p^(M.factorization p))) *
              p^((postoMW E).toNat + imageRank E.toAffine.Point p (M.factorization p))) ∧
        (coefLider Lc).re * (ordemTorsao E : ℝ)^2=finiteArithmeticProduct E M) :
    ATK.Conditional.BSD.RefinedOpen modeloCompleto := by
  apply refinedOpen_iff_finite_residual.mpr
  intro E hE
  letI := hE
  obtain ⟨Lc,M,hM,hbound,hcoef⟩ := h E hE
  exact ⟨Lc,M,hM,fun p hp => (selmer_step_upper_bound_iff E p (M.factorization p) hp).mp
    (hbound p hp),hcoef⟩

#print axioms sha_finite_from_selmer_step_bounds
#print axioms original_refined_consumer_of_selmer_step_bounds
#print axioms rational_torsion_rank_zero
#print axioms selmer_step_free_rank_iff
#print axioms sha_annihilator_from_selmer_steps
#print axioms selmer_raw_card
#print axioms selmer_card_coprime_mul
#print axioms selmer_card_prime_product
#print axioms selmer_prime_power_card
#print axioms selmer_prime_power_step
#print axioms selmer_step_minimal_iff
#print axioms selmer_step_upper_bound_iff
end ATK.BSDSelmerPrimeArithmetic

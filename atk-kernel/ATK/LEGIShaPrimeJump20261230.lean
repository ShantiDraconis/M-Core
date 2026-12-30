import ATK.LEGIShaExactPrimeSpectrum20261230
import Mathlib.Data.Nat.Factorization.PrimePow
open scoped BigOperators
open Classical
namespace ATK.LEGIShaPrimeJump
open ATK.BSDShaLCMExhaustion ATK.FiniteTorsionLayers
open ATK.LEGIShaExactPrimeSpectrum ATK.BSDShaLayerDimensions ATK.BSDShaPrimaryStructure

/-- The exact level of each prime in the cofinal scale is recovered from the
first level at which its power can appear. No exponent is preassigned. -/
theorem scale_prime_power_iff (p e k : ℕ) (hp : p.Prime) (he : 0<e) :
    p^e ∣ scale k ↔ p^e ≤ k := by
  constructor
  · induction k with
    | zero =>
      intro h
      have hle := Nat.le_of_dvd (show 0<scale 0 from scale_pos 0) h
      have hpow : 1 < p^e := one_lt_pow₀ hp.one_lt he.ne'
      change p^e≤1 at hle
      omega
    | succ k ih =>
      intro h
      have hh := (hp.pow_dvd_iff_le_factorization (scale_pos (k+1)).ne').mp h
      change e ≤ (Nat.lcm (scale k) (k+1)).factorization p at hh
      rw [Nat.factorization_lcm (scale_pos k).ne' (Nat.succ_ne_zero k),Finsupp.sup_apply] at hh
      rcases le_max_iff.mp hh with h₁|h₂
      · exact (ih ((hp.pow_dvd_iff_le_factorization (scale_pos k).ne').mpr h₁)).trans (Nat.le_succ _)
      · exact Nat.le_of_dvd (Nat.succ_pos _) ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero k)).mpr h₂)
  · exact dvd_scale (pow_pos hp.pos _)

theorem scale_factorization_exact (p e : ℕ) (hp : p.Prime) :
    (scale (p^(e+1)-1)).factorization p=e := by
  let k := p^(e+1)-1
  have hpw : 0<p^(e+1) := pow_pos hp.pos _
  change (scale k).factorization p=e
  apply le_antisymm
  · by_contra hn
    have hh : e+1 ≤ (scale k).factorization p := by omega
    have hdiv := (hp.pow_dvd_iff_le_factorization (scale_pos k).ne').mpr hh
    have hle := (scale_prime_power_iff p (e+1) k hp (by omega)).mp hdiv
    dsimp [k] at hle
    omega
  · by_cases he : e=0
    · simp [he]
    · apply (hp.pow_dvd_iff_le_factorization (scale_pos k).ne').mp
      apply (scale_prime_power_iff p e k hp (Nat.pos_of_ne_zero he)).mpr
      have hh : p^e < p^(e+1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
      dsimp [k]
      omega

/-- A composite index that is not a prime power can never create a new
arithmetic component. This is independent of the group being studied. -/
theorem scale_plateau_non_prime_power (k : ℕ) (h : ¬ IsPrimePow (k+1)) :
    scale (k+1) = scale k := by
  change Nat.lcm (scale k) (k+1) = scale k
  apply Nat.lcm_eq_left
  apply (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) (scale_pos k).ne').mp
  intro p
  by_cases he : (k+1).factorization p=0
  · simp [he]
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr he)
    apply (hp.pow_dvd_iff_le_factorization (scale_pos k).ne').mp
    apply (scale_prime_power_iff p _ k hp (Nat.pos_of_ne_zero he)).mpr
    have hdiv := Nat.ordProj_dvd (k+1) p
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hdiv
    have hne : p^((k+1).factorization p) ≠ k+1 := fun eq =>
      h (by rw [←eq]; exact hp.isPrimePow.pow he)
    omega

variable (G : Type*) [AddCommGroup G]
theorem B_plateau_non_prime_power (k : ℕ) (h : ¬ IsPrimePow (k+1)) :
    B G (k+1)=B G k := by
  change Nat.card (layer G (scale (k+1)))=Nat.card (layer G (scale k))
  rw [scale_plateau_non_prime_power k h]

/-- A single prime-power activation changes exactly one exponent. The
multiplicative factor is the cardinality of the corresponding residual
layer, not a bound of two. -/
theorem prime_power_jump (p e : ℕ) (hp : p.Prime) :
    B G (p^(e+1)) =
      B G (p^(e+1)-1) * Nat.card (imageLayer G p e) := by
  let k := p^(e+1)-1
  let m := ordCompl[p] (scale k)
  have hk : k+1=p^(e+1) := by dsimp [k]; have := pow_pos hp.pos (e+1); omega
  have hs : scale k=p^e*m := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (scale k) p
    change p^((scale k).factorization p)*m=scale k at h
    have hv : (scale k).factorization p=e := scale_factorization_exact p e hp
    rw [hv] at h
    exact h.symm
  have hc : p.Coprime m := Nat.coprime_ordCompl hp (scale_pos k).ne'
  have hnext : scale (k+1)=p^(e+1)*m := by
    change Nat.lcm (scale k) (k+1)=_
    rw [hs,hk,pow_succ,mul_comm (p^e) m,mul_comm (p^e) p]
    change lcm (m*p^e) (p*p^e)=_
    rw [lcm_mul_right,normalize_eq]
    change Nat.lcm m p * p^e = p*p^e*m
    rw [hc.symm.lcm_eq_mul]
    ring
  rw [←hk]
  change Nat.card (layer G (scale (k+1)))=Nat.card (layer G (scale k))*Nat.card (imageLayer G p e)
  rw [hnext,hs,card_coprime_layer_mul G _ _ (hc.pow_left (e+1)),
    card_coprime_layer_mul G _ _ (hc.pow_left e),successive_card_identity G p e]
  ring

open ATK.BSDRefinada ATK.BSDEllipticSelmerUnconditional
theorem sha_prime_power_jump (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p e : ℕ) (hp : p.Prime) :
    B (sha E) (p^(e+1)) =
      B (sha E) (p^(e+1)-1) * p^(imageRank (sha E) p e) := by
  rw [prime_power_jump (sha E) p e hp,card_image_pow_rank (sha E) p e hp (finite_sha_layer E p hp.pos)]

/-- Every strict activation is parametrized by a genuine prime p and the
positive dimension of its residual layer. No composite ghost jumps. -/
theorem sha_jump_iff_positive_rank (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p e : ℕ) (hp : p.Prime) :
    B (sha E) (p^(e+1)-1) < B (sha E) (p^(e+1)) ↔ 0 < imageRank (sha E) p e := by
  rw [sha_prime_power_jump E p e hp]
  have hb : 0 < B (sha E) (p^(e+1)-1) :=
    B_pos _ (fun k => finite_sha_layer E (scale k) (scale_pos k)) _
  nth_rw 1 [←Nat.mul_one (B (sha E) (p^(e+1)-1))]
  rw [Nat.mul_lt_mul_left hb]
  constructor
  · intro h
    by_contra hzero
    have he : imageRank (sha E) p e=0 := by omega
    simp [he] at h
  · exact fun h => one_lt_pow₀ hp.one_lt h.ne'

theorem sha_strict_jump_witness (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (k : ℕ) :
    B (sha E) k < B (sha E) (k+1) ↔
      ∃ p e : ℕ, p.Prime ∧ k+1=p^(e+1) ∧ 0 < imageRank (sha E) p e := by
  constructor
  · intro h
    have hpw : IsPrimePow (k+1) := by
      by_contra hn
      rw [B_plateau_non_prime_power _ k hn] at h
      exact (lt_irrefl _ h).elim
    obtain ⟨p,j,hp,hj,heq⟩ := (isPrimePow_nat_iff _).mp hpw
    have hjpos : 0<j := hj
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
    change p^(e+1)=k+1 at heq
    exact ⟨p,e,hp,heq.symm,(sha_jump_iff_positive_rank E p e hp).mp (by simpa only [heq,Nat.add_sub_cancel] using h)⟩
  · rintro ⟨p,e,hp,heq,hpos⟩
    have hh := (sha_jump_iff_positive_rank E p e hp).mpr hpos
    simpa only [←heq,Nat.add_sub_cancel] using hh

/-- A surviving prime above a proposed global cardinal bound certifies
failure of that bound at the exact finite layer p, not at an unspecified
asymptotic limit. -/
theorem sha_bound_refuted_by_active_large_prime (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N p : ℕ) (hp : p.Prime) (hN : N<p) (hd : 0 < imageRank (sha E) p 0) :
    N < B (sha E) p := by
  have h := sha_prime_power_jump E p 0 hp
  simp only [Nat.zero_add,pow_one] at h
  rw [h]
  have hb : 0 < B (sha E) (p-1) :=
    B_pos _ (fun k => finite_sha_layer E (scale k) (scale_pos k)) _
  have hpow : p ≤ p^(imageRank (sha E) p 0) := by
    nth_rw 1 [←pow_one p]
    exact Nat.pow_le_pow_right hp.pos hd
  exact hN.trans_le (hpow.trans (Nat.le_mul_of_pos_left _ hb))

theorem sha_infinite_prime_support_forces_unbounded_B
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hinf : ∀ N : ℕ, ∃ p, p.Prime ∧ N<p ∧ 0 < imageRank (sha E) p 0) :
    ∀ N : ℕ, ∃ k, N < B (sha E) k := by
  intro N
  obtain ⟨p,hp,hN,hd⟩ := hinf N
  exact ⟨p,sha_bound_refuted_by_active_large_prime E N p hp hN hd⟩

#print axioms sha_bound_refuted_by_active_large_prime
#print axioms sha_infinite_prime_support_forces_unbounded_B
#print axioms sha_jump_iff_positive_rank
#print axioms sha_strict_jump_witness
#print axioms scale_prime_power_iff
#print axioms scale_factorization_exact
#print axioms scale_plateau_non_prime_power
#print axioms B_plateau_non_prime_power
#print axioms prime_power_jump
#print axioms sha_prime_power_jump
end ATK.LEGIShaPrimeJump

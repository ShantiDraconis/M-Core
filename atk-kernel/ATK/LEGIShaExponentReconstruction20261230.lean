import ATK.LEGIShaPrimeJump20261230
open Classical
namespace ATK.LEGIShaExponentReconstruction
open ATK.FiniteTorsionLayers ATK.BSDShaLayerDimensions ATK.BSDShaPrimaryStructure
open ATK.BSDShaPrimaryQuotients
variable (G : Type*) [AddCommGroup G]

/-- Rank zero is equivalent to vanishing of every explicit residual image,
not the disappearance of its underlying input points. -/
theorem rank_zero_iff_residual_annihilation (p e : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) :
    imageRank G p e=0 ↔ ∀ x : layer G (p^(e+1)), p^e • x.val=0 := by
  constructor
  · intro h x
    have hcard := card_image_pow_rank G p e hp hf
    rw [h,pow_zero] at hcard
    have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
    let z : imageLayer G p e := ⟨successiveMap G p e x,⟨x,rfl⟩⟩
    have hz : z=0 := hsub.elim _ _
    exact congrArg (fun y : imageLayer G p e => y.val.val) hz
  · intro h
    have hs : Subsingleton (imageLayer G p e) := ⟨fun x y => by
      obtain ⟨a,ha⟩ := x.property
      obtain ⟨b,hb⟩ := y.property
      have hzero (z : layer G (p^(e+1))) : successiveMap G p e z=0 :=
        Subtype.ext (h z)
      apply Subtype.ext
      rw [←ha,←hb,hzero,hzero]⟩
    have hc : Nat.card (imageLayer G p e)=1 := Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩
    rw [card_image_pow_rank G p e hp hf] at hc
    by_contra hn
    have hh : 1<p^(imageRank G p e) := one_lt_pow₀ hp.one_lt hn
    omega

/-- A single nonzero prime-rank at the proposed exponent extracts an
element not annihilated by that exponent. Conversely, if every exact
prime residual vanishes, no torsion order can escape the proposed M. -/
theorem annihilator_iff_zero_prime_residual (M : ℕ) (hM : 0<M)
    (ht : ∀ x : G, ∃ n : ℕ, 0<n ∧ n • x=0)
    (hf : ∀ p : ℕ, p.Prime → Finite (layer G p)) :
    (∀ x : G, M • x=0) ↔
      ∀ p : ℕ, p.Prime → imageRank G p (M.factorization p)=0 := by
  constructor
  · intro h p hp
    let e := M.factorization p
    let m := ordCompl[p] M
    have hm : p.Coprime m := Nat.coprime_ordCompl hp hM.ne'
    have hprod : p^e*m=M := Nat.ordProj_mul_ordCompl_eq_self M p
    apply (rank_zero_iff_residual_annihilation G p e hp (hf p hp)).mpr
    intro x
    have hpx : p • (p^e • x.val)=0 := by
      rw [←mul_nsmul,←pow_succ]
      exact x.property
    have hmx : m • (p^e • x.val)=0 := by
      rw [←mul_nsmul,hprod]
      exact h x.val
    have hzero : p.gcd m • (p^e • x.val)=0 := gcd_nsmul_eq_zero.mpr ⟨hpx,hmx⟩
    rwa [hm.gcd_eq_one,one_nsmul] at hzero
  · intro h x
    let N := addOrderOf x
    obtain ⟨n,hn,hx⟩ := ht x
    have hNdvd : N ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
    have hN : N ≠ 0 := fun hz => hn.ne' (by simpa [hz] using hNdvd)
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    apply (Nat.factorization_le_iff_dvd hN hM.ne').mp
    intro p
    by_contra hn
    let e := M.factorization p
    have he : e+1≤N.factorization p := by omega
    have hnp : N.factorization p ≠ 0 := by omega
    have hp : p.Prime :=
      Nat.prime_of_mem_primeFactors (Nat.support_factorization N ▸ Finsupp.mem_support_iff.mpr hnp)
    obtain ⟨q,hq⟩ := (hp.pow_dvd_iff_le_factorization hN).mpr he
    have hqpos : 0<q := by
      by_contra hz
      have hqz : q=0 := by omega
      exact hN (by simp [hq,hqz])
    let y : layer G (p^(e+1)) := ⟨q • x, by
      change p^(e+1) • (q • x)=0
      rw [←mul_nsmul,Nat.mul_comm,←hq]
      exact addOrderOf_nsmul_eq_zero x⟩
    have hy := (rank_zero_iff_residual_annihilation G p e hp (hf p hp)).mp (h p hp) y
    change p^e • (q • x)=0 at hy
    rw [←mul_nsmul,Nat.mul_comm] at hy
    have hd : N ∣ p^e*q := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hy
    have hlt : p^e*q<N := by
      rw [hq]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega)) hqpos
    have hh : 0<p^e*q := Nat.mul_pos (pow_pos hp.pos _) hqpos
    exact (not_lt_of_ge (Nat.le_of_dvd hh hd)) hlt

open ATK.BSDRefinada ATK.BSDEllipticSelmerUnconditional ATK.BSDShaTorsion

theorem sha_annihilator_iff_exact_zero_prime_residual (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (M : ℕ) (hM : 0<M) :
    (∀ x : sha E, M • x=0) ↔ ∀ p : ℕ, p.Prime → imageRank (sha E) p (M.factorization p)=0 :=
  annihilator_iff_zero_prime_residual (sha E) M hM (sha_torsion E) (fun p hp => finite_sha_layer E p hp.pos)

/-- The prime valuation of the true minimal annihilator is exactly the
first vanishing residual rank. Thus no arbitrary exponent is inserted. -/
theorem exponent_factorization_iff_first_zero (p e : ℕ) (hp : p.Prime)
    (hexp : 0<AddMonoid.exponent G)
    (hf : ∀ q : ℕ, q.Prime → Finite (layer G q)) :
    imageRank G p e=0 ↔ (AddMonoid.exponent G).factorization p≤e := by
  let M := AddMonoid.exponent G
  have ht : ∀ x : G, ∃ n : ℕ, 0<n ∧ n • x=0 :=
    fun x => ⟨M,hexp,AddMonoid.exponent_nsmul_eq_zero x⟩
  have hzero := (annihilator_iff_zero_prime_residual G M hexp ht hf).mp
    (AddMonoid.exponent_nsmul_eq_zero (G:=G))
  constructor
  · intro h
    let N := p^e * ordCompl[p] M
    have hN : 0<N := Nat.mul_pos (pow_pos hp.pos _) (Nat.ordCompl_pos p hexp.ne')
    have hfac : N.factorization = Finsupp.single p e + Finsupp.erase p M.factorization := by
      dsimp [N]
      rw [Nat.factorization_mul (pow_pos hp.pos e).ne' (Nat.ordCompl_pos p hexp.ne').ne',
        hp.factorization_pow,Nat.factorization_ordCompl]
    have hkill : ∀ x : G, N • x=0 := by
      apply (annihilator_iff_zero_prime_residual G N hN ht hf).mpr
      intro q hq
      rw [hfac,Finsupp.add_apply]
      by_cases heq : q=p
      · subst q
        rw [Finsupp.single_eq_same,Finsupp.erase_same,add_zero]
        exact h
      · rw [Finsupp.single_eq_of_ne heq,Finsupp.erase_ne heq,zero_add]
        exact hzero q hq
    have hdvd : M∣N := AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr hkill
    have hh := (Nat.factorization_le_iff_dvd hexp.ne' hN.ne').mpr hdvd p
    rw [hfac,Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.erase_same,add_zero] at hh
    exact hh
  · intro h
    have hm : Antitone (imageRank G p) := antitone_nat_of_succ_le (fun k => rank_antitone_step G p k hp (hf p hp))
    have hle := hm h
    rw [hzero p hp] at hle
    exact Nat.le_zero.mp hle

/-- When global finiteness is established, the minimal exponent is recovered
from prime ranks with no independent free parameter. -/
theorem sha_exponent_factorization_iff_first_zero (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p e : ℕ) (hp : p.Prime) (hexp : 0<AddMonoid.exponent (sha E)) :
    imageRank (sha E) p e=0 ↔ (AddMonoid.exponent (sha E)).factorization p≤e :=
  exponent_factorization_iff_first_zero (sha E) p e hp hexp (fun q hq => finite_sha_layer E q hq.pos)

/-- Inverse witness extraction: a surviving prime residual produces an
explicit witness in the NEXT prime-power layer that refutes the proposed
global exponent M. The witness does not require the group to be finite. -/
theorem counterexample_of_positive_prime_residual (M p : ℕ) (hM : 0<M) (hp : p.Prime)
    (hf : Finite (layer G p)) (h : 0 < imageRank G p (M.factorization p)) :
    ∃ x : layer G (p^(M.factorization p+1)), M • x.val ≠ 0 := by
  let e := M.factorization p
  let m := ordCompl[p] M
  have hc : p.Coprime m := Nat.coprime_ordCompl hp hM.ne'
  have hprod : p^e*m=M := Nat.ordProj_mul_ordCompl_eq_self M p
  have hnon : ¬ ∀ x : layer G (p^(e+1)), p^e • x.val=0 := fun hx => by
    have hzero := (rank_zero_iff_residual_annihilation G p e hp hf).mpr hx
    exact (Nat.ne_of_gt h) hzero
  push_neg at hnon
  obtain ⟨x,hx⟩ := hnon
  refine ⟨x,?_⟩
  intro hk
  have hpz : p • (p^e • x.val)=0 := by
    rw [←mul_nsmul,←pow_succ]
    exact x.property
  have hmz : m • (p^e • x.val)=0 := by
    rw [←mul_nsmul,hprod]
    exact hk
  have hz : p.gcd m • (p^e • x.val)=0 := gcd_nsmul_eq_zero.mpr ⟨hpz,hmz⟩
  rw [hc.gcd_eq_one,one_nsmul] at hz
  exact hx hz

theorem sha_counterexample_of_positive_prime_residual (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (M p : ℕ) (hM : 0<M) (hp : p.Prime)
    (h : 0 < imageRank (sha E) p (M.factorization p)) :
    ∃ x : layer (sha E) (p^(M.factorization p+1)), M • x.val ≠ 0 :=
  counterexample_of_positive_prime_residual (sha E) M p hM hp (finite_sha_layer E p hp.pos) h

#print axioms counterexample_of_positive_prime_residual
#print axioms sha_counterexample_of_positive_prime_residual
#print axioms exponent_factorization_iff_first_zero
#print axioms sha_exponent_factorization_iff_first_zero
#print axioms rank_zero_iff_residual_annihilation
#print axioms annihilator_iff_zero_prime_residual
#print axioms sha_annihilator_iff_exact_zero_prime_residual
end ATK.LEGIShaExponentReconstruction

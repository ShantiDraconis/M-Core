import ATK.BSDShaPairingRadical20261231
import ATK.LEGIShaExponentReconstruction20261230

open Classical WeierstrassCurve
open scoped BigOperators
namespace ATK.BSDShaGlobalObstruction

open ATK.FiniteTorsionLayers ATK.BSDShaLayerDimensions
open ATK.BSDShaPersistentPrimary ATK.LEGIShaExponentReconstruction
open ATK.BSDRefinada ATK.BSDEllipticSelmerUnconditional
open ATK.BSDShaTorsion

/-- Bounded prime support and a vanishing residual at each of those primes
give a concrete positive annihilator, without assuming Sha finite. -/
theorem sha_annihilator_from_finite_support
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (S : Finset ℕ) (hS : ∀ p, p ∈ S → p.Prime)
    (hout : ∀ p, p.Prime → p ∉ S → imageRank (sha E) p 0 = 0)
    (e : ℕ → ℕ) (he : ∀ p, p ∈ S → imageRank (sha E) p (e p) = 0) :
    0 < (∏ p ∈ S, p ^ e p) ∧
      ∀ x : sha E, (∏ p ∈ S, p ^ e p) • x = 0 := by
  let M := ∏ p ∈ S, p ^ e p
  have hM : 0 < M := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  refine ⟨hM, (sha_annihilator_iff_exact_zero_prime_residual E M hM).mpr ?_⟩
  intro p hp
  have hm : Antitone (imageRank (sha E) p) :=
    antitone_nat_of_succ_le (fun n => rank_antitone_step (sha E) p n hp (finite_sha_layer E p hp.pos))
  by_cases hs : p ∈ S
  · have hd : p ^ e p ∣ M := Finset.dvd_prod_of_mem (fun q => q ^ e q) hs
    have hle := (hp.pow_dvd_iff_le_factorization hM.ne').mp hd
    exact Nat.le_zero.mp ((hm hle).trans (he p hs).le)
  · exact Nat.le_zero.mp ((hm (Nat.zero_le _)).trans (hout p hp hs).le)

theorem sha_finite_of_finite_support_and_no_towers
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (S : Finset ℕ) (hS : ∀ p, p ∈ S → p.Prime)
    (hout : ∀ p, p.Prime → p ∉ S → imageRank (sha E) p 0 = 0)
    (hno : ∀ p, p ∈ S → ¬ ∃ a : ℕ → sha E, a 0 ≠ 0 ∧
      (∀ k,p • a (k+1)=a k) ∧ ∀ k, addOrderOf (a k)=p^(k+1)) :
    Finite (sha E) := by
  have hz (p : ℕ) (hs : p ∈ S) : ∃ k, imageRank (sha E) p k = 0 := by
    have hp := hS p hs
    obtain ⟨K,d,hstab⟩ := primary_rank_stabilizes (sha E) p hp (finite_sha_layer E p hp.pos)
    have hd : d = 0 := by
      by_contra hne
      exact hno p hs ((positive_stable_rank_iff_exact_tower (sha E) p K d hp
        (finite_sha_layer E p hp.pos) hstab).mp (Nat.pos_of_ne_zero hne))
    exact ⟨K,(hstab K le_rfl).trans hd⟩
  let e (p : ℕ) : ℕ := if h : p ∈ S then (hz p h).choose else 0
  have he (p : ℕ) (hs : p ∈ S) : imageRank (sha E) p (e p) = 0 := by
    unfold e
    rw [dif_pos hs]
    exact (hz p hs).choose_spec
  obtain ⟨hM,hkill⟩ := sha_annihilator_from_finite_support E S hS hout e he
  letI := finite_sha_layer E _ hM
  exact Finite.of_injective (fun x : sha E => (⟨x,hkill x⟩ : layer (sha E) (∏ p ∈ S, p ^ e p)))
    (fun _ _ h => congrArg Subtype.val h)

/-- If actual Sha is infinite, its unboundedness must manifest either
as arbitrarily large active primes, or a single coherent exact-order
tower over one prime. These alternatives are independent of the BSD
leading coefficient and any choice of pairing. -/
theorem infinite_sha_obstruction
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hinf : ¬ Finite (sha E)) :
    (∀ N : ℕ, ∃ p, p.Prime ∧ N < p ∧ 0 < imageRank (sha E) p 0) ∨
      ∃ p, p.Prime ∧ ∃ a : ℕ → sha E, a 0 ≠ 0 ∧
        (∀ k,p • a (k+1)=a k) ∧ ∀ k, addOrderOf (a k)=p^(k+1) := by
  classical
  by_cases hlarge : ∀ N : ℕ, ∃ p, p.Prime ∧ N < p ∧ 0 < imageRank (sha E) p 0
  · exact Or.inl hlarge
  · right
    by_contra ht
    push_neg at hlarge
    obtain ⟨N,hN⟩ := hlarge
    let S := (Finset.range (N+1)).filter Nat.Prime
    apply hinf
    apply sha_finite_of_finite_support_and_no_towers E S
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp hpS
      have hgt : N < p := by
        by_contra hh
        apply hpS
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
      have hh := hN p hp hgt
      omega
    · intro p hp ha
      exact ht ⟨p,(Finset.mem_filter.mp hp).2,ha⟩

/-- The two obstructions are also sufficient for infinitude. In particular
no other abstract failure mode remains once the actual finite p-layers
have been constructed. -/
theorem infinite_sha_iff_obstruction
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ¬ Finite (sha E) ↔
      (∀ N : ℕ, ∃ p, p.Prime ∧ N < p ∧ 0 < imageRank (sha E) p 0) ∨
      ∃ p, p.Prime ∧ ∃ a : ℕ → sha E, a 0 ≠ 0 ∧
        (∀ k,p • a (k+1)=a k) ∧ ∀ k, addOrderOf (a k)=p^(k+1) := by
  refine ⟨infinite_sha_obstruction E,?_⟩
  intro ho hf
  letI : Finite (sha E) := hf
  rcases ho with hl | ⟨p,hp,a,ha,hstep,hord⟩
  · obtain ⟨k,hk⟩ := ATK.LEGIShaPrimeJump.sha_infinite_prime_support_forces_unbounded_B E hl (Nat.card (sha E))
    -- The bound here is the cardinal of the actual Sha, not a proposed parameter.
    have hh : ATK.BSDShaLCMExhaustion.B (sha E) k ≤ Nat.card (sha E) :=
      Nat.card_le_card_of_injective
        (fun x : ATK.BSDShaLCMExhaustion.L (sha E) k => x.val) Subtype.val_injective
    exact (not_lt_of_ge hh) hk
  · have ha' : Function.Injective a := by
      intro i j h
      have hpow : p^(i+1)=p^(j+1) := by rw [←hord i,←hord j,h]
      rcases lt_trichotomy i j with hlt|heq|hgt
      · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right hp.one_lt (show i + 1 < j + 1 by omega))) hpow)
      · exact heq
      · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right hp.one_lt (show j + 1 < i + 1 by omega))) hpow.symm)
    letI : Finite ℕ := Finite.of_injective a ha'
    exact not_finite ℕ

/-- Nondegeneracy on the full actual Sha kills the tower branch; the
remaining obstruction is precisely arbitrarily large active primes.
No assertion of the nondegeneracy of Cassels–Tate is made here. -/
theorem infinite_sha_iff_large_primes_of_pairing
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {A : Type*} [AddCommGroup A] (b : sha E →+ (sha E →+ A))
    (h : ∀ x : sha E, (∀ y : sha E, b x y = 0) → x = 0) :
    ¬ Finite (sha E) ↔ ∀ N : ℕ, ∃ p, p.Prime ∧ N < p ∧
      0 < imageRank (sha E) p 0 := by
  constructor
  · intro hinf
    rcases infinite_sha_obstruction E hinf with hp | ⟨p,hp,a,ha,hstep,hord⟩
    · exact hp
    · have hkill : p^1 • a 0 = 0 := by
        have hh := addOrderOf_nsmul_eq_zero (a 0)
        rw [hord 0] at hh
        exact hh
      let x : persistentPrimary (sha E) p :=
        ⟨a 0,⟨⟨1,hkill⟩,tower_implies_infinite_depth (sha E) p a hstep⟩⟩
      have hzero : a 0 = 0 :=
        h _ (fun y => (ATK.BSDShaPairingRadical.sha_persistent_radical E p hp b x y).1)
      exact (ha hzero).elim
  · exact fun hp => (infinite_sha_iff_obstruction E).mpr (Or.inl hp)

#print axioms sha_annihilator_from_finite_support
#print axioms sha_finite_of_finite_support_and_no_towers
#print axioms infinite_sha_obstruction
#print axioms infinite_sha_iff_obstruction
#print axioms infinite_sha_iff_large_primes_of_pairing
end ATK.BSDShaGlobalObstruction

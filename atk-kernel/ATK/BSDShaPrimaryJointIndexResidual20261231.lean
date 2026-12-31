import ATK.BSDShaJointIndexStabilization20261231
import ATK.BSDShaGlobalObstruction20261231

/-! Prime-local exact splitting-index criterion, not a uniform bound or BSD
proof. The two residuals are genuine finite prime support and bounded primary
splitting-index towers, with explicit counterexamples from exact-order towers. -/
namespace ATK.BSDShaPrimaryJointIndexResidual
set_option linter.style.haveILetI false
open Classical WeierstrassCurve
open ATK.BSDRefinada ATK.FiniteTorsionLayers
open ATK.BSDShaLayerDimensions ATK.BSDShaSubgroupJointIndex
open ATK.BSDShaJointIndexStabilization ATK.BSDShaGlobalObstruction ATK.BSDShaLCMExhaustion
open ATK.BSDEllipticSelmerUnconditional

noncomputable def primaryJointIndex (E : WeierstrassCurve ℚ) (p k : ℕ) : ℕ :=
  subgroupIndex E (layer (sha E) (p^k))

theorem prime_first_index_pos (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    0 < primaryJointIndex E p 1 := by
  letI := finite_sha_layer E (p^1) (pow_pos hp.pos 1)
  exact subgroupIndex_pos E _

theorem prime_dvd_first_index_iff_active (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    p ∣ primaryJointIndex E p 1 ↔ 0 < imageRank (sha E) p 0 := by
  rw [primaryJointIndex,pow_one]
  letI := finite_sha_layer E p hp.pos
  rw [prime_dvd_jointIndex_iff_card E _ p hp]
  have hc := card_layer_eq_pow_rank_sum (sha E) p 1 hp (finite_sha_layer E p hp.pos)
  rw [pow_one,Finset.sum_range_one] at hc
  rw [hc]
  generalize imageRank (sha E) p 0 = d
  cases d with
  | zero => simp [hp.ne_one]
  | succ k =>
      simp only [Nat.zero_lt_succ,iff_true]
      exact ⟨p^k,by rw [pow_succ,Nat.mul_comm]⟩

theorem first_index_one_iff_rank_zero (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    primaryJointIndex E p 1 = 1 ↔ imageRank (sha E) p 0 = 0 := by
  constructor
  · intro hi
    by_contra hne
    have h := (prime_dvd_first_index_iff_active E p hp).mpr (Nat.pos_of_ne_zero hne)
    rw [hi] at h
    exact hp.ne_one (Nat.dvd_one.mp h)
  · intro hr
    rw [primaryJointIndex,pow_one]
    letI := finite_sha_layer E p hp.pos
    have hc := card_layer_eq_pow_rank_sum (sha E) p 1 hp (finite_sha_layer E p hp.pos)
    rw [pow_one,Finset.sum_range_one,hr,pow_zero] at hc
    have h := subgroupIndex_dvd_square E (layer (sha E) p)
    rw [hc,one_pow] at h
    exact Nat.dvd_one.mp h

theorem primaryJointIndex_dvd_succ (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    primaryJointIndex E p k ∣ primaryJointIndex E p (k+1) := by
  letI := finite_sha_layer E (p^k) (pow_pos hp.pos k)
  letI := finite_sha_layer E (p^(k+1)) (pow_pos hp.pos (k+1))
  change subgroupIndex E (layer (sha E) (p^k)) ∣
    subgroupIndex E (layer (sha E) (p^(k+1)))
  apply subgroupIndex_dvd_of_le E
  intro a ha
  change p^k • a = 0 at ha
  change p^(k+1) • a = 0
  rw [pow_succ, mul_nsmul, ha, nsmul_zero]

theorem primaryJointIndex_dvd (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) {i j : ℕ} (h : i ≤ j) :
    primaryJointIndex E p i ∣ primaryJointIndex E p j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih => exact ih.trans (primaryJointIndex_dvd_succ E p hp j)

theorem primaryJointIndex_mono (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) : Monotone (primaryJointIndex E p) := by
  intro i j hij
  letI := finite_sha_layer E (p^j) (pow_pos hp.pos j)
  exact Nat.le_of_dvd (show 0 < primaryJointIndex E p j from subgroupIndex_pos E _)
    (primaryJointIndex_dvd E p hp hij)

theorem bounded_primaryIndex_stabilizes (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) (B : ℕ) (hB : ∀ k, primaryJointIndex E p k ≤ B) :
    ∃ K : ℕ, ∀ k ≥ K, primaryJointIndex E p k = primaryJointIndex E p K :=
  nat_monotone_stabilizes _ (primaryJointIndex_mono E p hp) B hB

/-- Actual exact-order primary tower forces arbitrarily large simultaneous
splitting-index values; a proposed bound is refuted at an explicit stage. -/
theorem exact_tower_forces_unbounded_primaryIndex (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) (a : ℕ → sha E)
    (hord : ∀ k, addOrderOf (a k)=p^(k+1)) :
    ∀ B : ℕ, B < primaryJointIndex E p (B+1) := by
  intro B
  letI := finite_sha_layer E (p^(B+1)) (pow_pos hp.pos _)
  have hk : p^(B+1) • a B = 0 := by
    rw [←hord B]
    exact addOrderOf_nsmul_eq_zero _
  have hd := period_dvd_subgroupIndex E (layer (sha E) (p^(B+1))) (a B) hk
  rw [hord B] at hd
  have hpow : B < p^(B+1) := by
    have h1 : B+1 < 2^(B+1) := Nat.lt_two_pow_self
    have h2 := Nat.pow_le_pow_left hp.two_le (B+1)
    omega
  exact hpow.trans_le (Nat.le_of_dvd (subgroupIndex_pos E _) hd)

/-- Explicit two-way residual of genuine arithmetic index data. -/
def PrimaryIndexResidual (E : WeierstrassCurve ℚ) : Prop :=
  ∃ S : Finset ℕ, (∀ p∈S, p.Prime) ∧
    (∀ p, p.Prime → p∉S → primaryJointIndex E p 1=1) ∧
    (∀ p∈S, ∃ B : ℕ, ∀ k, primaryJointIndex E p k ≤ B)

theorem primaryIndexResidual_to_shaFinite (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : PrimaryIndexResidual E) : Finite (sha E) := by
  obtain ⟨S,hS,hout,hbound⟩ := h
  apply sha_finite_of_finite_support_and_no_towers E S hS
  · intro p hp hpS
    exact (first_index_one_iff_rank_zero E p hp).mp (hout p hp hpS)
  · intro p hpS
    rintro ⟨a,ha,hstep,hord⟩
    obtain ⟨B,hB⟩ := hbound p hpS
    exact (not_lt_of_ge (hB (B+1)))
      (exact_tower_forces_unbounded_primaryIndex E p (hS p hpS) a hord B)

theorem shaFinite_to_primaryIndexResidual (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : Finite (sha E)) : PrimaryIndexResidual E := by
  letI : Finite (sha E) := h
  letI : Finite (⊤ : AddSubgroup (sha E)) := inferInstance
  let B := subgroupIndex E ⊤
  have hbound (p k : ℕ) (hp : p.Prime) :
      primaryJointIndex E p k ≤ B := by
    letI := finite_sha_layer E (p^k) (pow_pos hp.pos k)
    exact Nat.le_of_dvd (subgroupIndex_pos E ⊤)
      (subgroupIndex_dvd_of_le E (le_top : layer (sha E) (p^k) ≤ ⊤))
  let S := (Finset.range (B+1)).filter Nat.Prime
  refine ⟨S,fun p hp => (Finset.mem_filter.mp hp).2,?_,?_⟩
  · intro p hp hpS
    apply (first_index_one_iff_rank_zero E p hp).mpr
    by_contra hn
    have hd := (prime_dvd_first_index_iff_active E p hp).mpr (Nat.pos_of_ne_zero hn)
    have hle := (Nat.le_of_dvd (prime_first_index_pos E p hp) hd).trans (hbound p 1 hp)
    exact hpS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)
  · intro p hp
    exact ⟨B,fun k => hbound p k (Finset.mem_filter.mp hp).2⟩

theorem shaFinite_iff_primaryIndexResidual (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Finite (sha E) ↔ PrimaryIndexResidual E :=
  ⟨shaFinite_to_primaryIndexResidual E,primaryIndexResidual_to_shaFinite E⟩

set_option pp.fullNames true
#print axioms primaryJointIndex
#print axioms prime_first_index_pos
#print axioms prime_dvd_first_index_iff_active
#print axioms first_index_one_iff_rank_zero
#print axioms primaryJointIndex_dvd_succ
#print axioms primaryJointIndex_dvd
#print axioms primaryJointIndex_mono
#print axioms bounded_primaryIndex_stabilizes
#print axioms exact_tower_forces_unbounded_primaryIndex
#print axioms PrimaryIndexResidual
#print axioms primaryIndexResidual_to_shaFinite
#print axioms shaFinite_to_primaryIndexResidual
#print axioms shaFinite_iff_primaryIndexResidual
end ATK.BSDShaPrimaryJointIndexResidual

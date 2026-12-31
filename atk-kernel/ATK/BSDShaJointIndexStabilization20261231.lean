import ATK.BSDShaSubgroupJointIndex20261231
import ATK.BSDShaLCMExhaustion20261230
import ATK.BSDShaArithmeticIndex20261231
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
The exact simultaneous splitting index on the original Sha.
This joins the independently realized cyclic and joint affine orbit routes,
without inserting an unproved global annihilator or identifying finite
fields with uniform finiteness of Sha.
-/
namespace ATK.BSDShaJointIndexStabilization
open Classical Field WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaJointOrbitDivisor
open ATK.BSDShaSubgroupJointIndex
open ATK.BSDEllipticSelmerUnconditional ATK.FiniteTorsionLayers
open ATK.BSDShaLCMExhaustion
open ATK.BSDShaMinimumSplittingDegree ATK.BSDShaArithmeticIndex
set_option maxHeartbeats 1000000

theorem realized_of_subgroup_le (E : WeierstrassCurve ℚ)
    {A B : AddSubgroup (sha E)} (h : A ≤ B) (d : ℕ) :
    SubgroupDegreeRealized E B d → SubgroupDegreeRealized E A d := by
  rintro ⟨F,hF,hdeg,hall⟩
  exact ⟨F,hF,hdeg,fun a ha => hall a (h ha)⟩

theorem subgroupIndex_pos (E : WeierstrassCurve ℚ)
    (A : AddSubgroup (sha E)) [Finite A] : 0 < subgroupIndex E A := by
  unfold subgroupIndex
  exact Nat.le_findGreatest (Nat.succ_le_of_lt (pow_pos (Nat.card_pos : 0<Nat.card A) 2))
    (fun d _ => one_dvd d)

theorem subgroupIndex_dvd_of_le (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {A B : AddSubgroup (sha E)} [Finite A] [Finite B] (h : A ≤ B) :
    subgroupIndex E A ∣ subgroupIndex E B :=
  (subgroup_common_iff_dvd_index E B _).mp fun d hd =>
    subgroupIndex_is_common E A d (realized_of_subgroup_le E h d hd)

theorem subgroupIndex_kills (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (A : AddSubgroup (sha E)) [Finite A] (a : sha E) (ha : a ∈ A) :
    subgroupIndex E A • a = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp (period_dvd_subgroupIndex E A a ha)

/-- The native joint index has exactly the same active primes as the
finite subgroup; Cauchy produces an actual element of order p, not a
synthetic counterexample. The square bound gives the reverse direction. -/
theorem prime_dvd_jointIndex_iff_card (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (A : AddSubgroup (sha E)) [Finite A] (p : ℕ) (hp : p.Prime) :
    p ∣ subgroupIndex E A ↔ p ∣ Nat.card A := by
  constructor
  · intro h
    have hc := h.trans (subgroupIndex_dvd_square E A)
    exact hp.dvd_of_dvd_pow hc
  · intro h
    letI : Fintype A := Fintype.ofFinite A
    letI : Fact p.Prime := ⟨hp⟩
    have h' : p ∣ Fintype.card A := by simpa [Nat.card_eq_fintype_card] using h
    obtain ⟨a,ha⟩ := exists_prime_addOrderOf_dvd_card p h'
    have hco : addOrderOf a.val = p := by
      change addOrderOf (A.subtype a) = p
      rw [addOrderOf_injective A.subtype Subtype.val_injective a]
      exact ha
    rw [←hco]
    exact period_dvd_subgroupIndex E A a.val a.property

/-- A single class and the complete cyclic subgroup it generates have
identical realized degrees. In the reverse direction correct the
relative coboundary inside the same field, then extend to every zsmul. -/
theorem realized_cyclic_iff_class (E : WeierstrassCurve ℚ) (a : sha E) (d : ℕ) :
    SubgroupDegreeRealized E (AddSubgroup.zmultiples a) d ↔ DegreeRealized E a d := by
  constructor
  · rintro ⟨F,hF,hdeg,hall⟩
    obtain ⟨f,hf,hzero⟩ := hall a (AddSubgroup.mem_zmultiples a)
    exact ⟨F,f,0,hF,hdeg,hf,fun σ hσ => by simpa using hzero σ hσ⟩
  · rintro ⟨F,f,Q,hF,hdeg,hf,hQ⟩
    obtain ⟨b,hb⟩ := ATK.BSDEllipticCoboundaryContinuity.continuous_coboundary E Q
    let g : cociclos E := f - b
    have hbmem : b ∈ cobordos E := ⟨Q,hb⟩
    have hb0 : QuotientAddGroup.mk' (cobordos E) b = 0 :=
      (QuotientAddGroup.eq_zero_iff (N:=cobordos E) b).mpr hbmem
    have hg : QuotientAddGroup.mk' (cobordos E) g = a.val := by
      change QuotientAddGroup.mk' (cobordos E) (f-b) = _
      rw [map_sub,hb0,sub_zero,hf]
    have hzero (σ : absoluteGaloisGroup ℚ) (hσ : σ ∈ F.fixingSubgroup) :
        (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0 := by
      change (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ -
        (b : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0
      exact sub_eq_zero.mpr ((hQ σ hσ).trans (hb σ).symm)
    refine ⟨F,hF,hdeg,?_⟩
    intro x hx
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    subst x
    refine ⟨k • g,?_,?_⟩
    · rw [map_zsmul,hg]
      rfl
    · intro σ hσ
      change k • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0
      rw [hzero σ hσ,zsmul_zero]

/-- A simultaneous splitting field is a genuine splitting field of each
individual class. Its joint gcd is divisible by the native individual gcd,
not merely by the class period. -/
theorem classIndex_dvd_jointIndex (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (A : AddSubgroup (sha E)) [Finite A] (a : sha E) (ha : a ∈ A) :
    arithmeticIndex E a ∣ subgroupIndex E A := by
  apply (subgroup_common_iff_dvd_index E A _).mp
  intro d hd
  obtain ⟨F,hF,hdeg,hall⟩ := hd
  obtain ⟨f,hf,hzero⟩ := hall a ha
  exact index_is_common E a d
    ⟨F,f,0,hF,hdeg,hf,fun σ hσ => by simpa using hzero σ hσ⟩

theorem lcm_classIndices_dvd_jointIndex (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (A : AddSubgroup (sha E)) [Fintype A] :
    Finset.univ.lcm (fun a : A => arithmeticIndex E a.val) ∣ subgroupIndex E A :=
  Finset.lcm_dvd (fun a _ => classIndex_dvd_jointIndex E A a.val a.property)

theorem finite_cyclic_subgroup (E : WeierstrassCurve ℚ) [E.IsElliptic] (a : sha E) :
    Finite (AddSubgroup.zmultiples a) := by
  obtain ⟨n,hn,ha⟩ := ATK.BSDShaTorsion.sha_torsion E a
  letI : Finite (layer (sha E) n) := finite_sha_layer E n hn
  have hle : AddSubgroup.zmultiples a ≤ layer (sha E) n :=
    AddSubgroup.zmultiples_le.mpr ha
  exact Finite.of_injective (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle)

theorem jointIndex_cyclic_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] (a : sha E) :
    subgroupIndex E (AddSubgroup.zmultiples a) = arithmeticIndex E a := by
  letI : Finite (AddSubgroup.zmultiples a) := finite_cyclic_subgroup E a
  apply Nat.dvd_antisymm
  · apply common_dvd_index E a
    intro d hd
    exact subgroupIndex_is_common E _ d ((realized_cyclic_iff_class E a d).mpr hd)
  · apply (subgroup_common_iff_dvd_index E _ _).mp
    intro d hd
    exact index_is_common E a d ((realized_cyclic_iff_class E a d).mp hd)

/-- Every lcm layer is finite even when Sha itself is not. The exact
arithmetic joint index follows the cumulative lcm exhaustion. -/
noncomputable def jointTowerIndex (E : WeierstrassCurve ℚ) (k : ℕ) : ℕ :=
  subgroupIndex E (L (sha E) k)

theorem jointTowerIndex_pos (E : WeierstrassCurve ℚ) [E.IsElliptic] (k : ℕ) :
    0 < jointTowerIndex E k := by
  letI : Finite (L (sha E) k) := finite_sha_layer E _ (scale_pos k)
  exact subgroupIndex_pos E _

theorem jointTowerIndex_dvd (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {i j : ℕ} (h : i ≤ j) : jointTowerIndex E i ∣ jointTowerIndex E j := by
  letI : Finite (L (sha E) i) := finite_sha_layer E _ (scale_pos i)
  letI : Finite (L (sha E) j) := finite_sha_layer E _ (scale_pos j)
  exact subgroupIndex_dvd_of_le E (L_mono (sha E) h)

theorem jointTowerIndex_mono (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Monotone (jointTowerIndex E) := fun i j h =>
  Nat.le_of_dvd (jointTowerIndex_pos E j) (jointTowerIndex_dvd E h)

theorem stable_jointTower_annihilator (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (K : ℕ) (hK : ∀ k ≥ K, jointTowerIndex E k = jointTowerIndex E K) :
    ∀ a : sha E, jointTowerIndex E K • a = 0 := by
  intro a
  obtain ⟨k,hk⟩ := covered (sha E) (ATK.BSDShaTorsion.sha_torsion E) a
  let j := max K k
  have haj : a ∈ L (sha E) j := L_mono (sha E) (le_max_right K k) hk
  letI : Finite (L (sha E) j) := finite_sha_layer E _ (scale_pos j)
  have hkill := subgroupIndex_kills E (L (sha E) j) a haj
  change jointTowerIndex E j • a = 0 at hkill
  rwa [hK j (le_max_left K k)] at hkill

/-- Uniform joint-index boundedness (arithmetic field splitting) is enough
for actual Sha finiteness. No bound on the sizes of individual layers is
assumed. Conversely finite Sha gives the square bound of the true card. -/
theorem sha_finite_iff_uniform_jointTowerIndex (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Finite (sha E) ↔ ∃ M : ℕ, ∀ k, jointTowerIndex E k ≤ M := by
  constructor
  · intro hf
    letI : Finite (sha E) := hf
    letI : Finite (⊤ : AddSubgroup (sha E)) := inferInstance
    refine ⟨subgroupIndex E ⊤,fun k => ?_⟩
    letI : Finite (L (sha E) k) := finite_sha_layer E _ (scale_pos k)
    exact Nat.le_of_dvd (subgroupIndex_pos E ⊤)
      (subgroupIndex_dvd_of_le E (le_top : L (sha E) k ≤ ⊤))
  · rintro ⟨M,hM⟩
    obtain ⟨K,hK⟩ := nat_monotone_stabilizes (jointTowerIndex E)
      (jointTowerIndex_mono E) M hM
    letI : Finite (layer (sha E) (jointTowerIndex E K)) :=
      finite_sha_layer E _ (jointTowerIndex_pos E K)
    exact Finite.of_injective
      (fun a : sha E => (⟨a,stable_jointTower_annihilator E K hK a⟩ :
        layer (sha E) (jointTowerIndex E K))) (fun _ _ ha => congrArg Subtype.val ha)

theorem sha_finite_iff_stable_jointTowerIndex (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Finite (sha E) ↔ ∃ K : ℕ, ∀ k ≥ K, jointTowerIndex E k = jointTowerIndex E K := by
  constructor
  · intro hf
    obtain ⟨M,hM⟩ := (sha_finite_iff_uniform_jointTowerIndex E).mp hf
    exact nat_monotone_stabilizes _ (jointTowerIndex_mono E) M hM
  · rintro ⟨K,hK⟩
    apply (sha_finite_iff_uniform_jointTowerIndex E).mpr
    refine ⟨jointTowerIndex E K,fun k => ?_⟩
    rcases le_total k K with h|h
    · exact jointTowerIndex_mono E h
    · exact (hK k h).le

set_option pp.fullNames true
#print axioms realized_of_subgroup_le
#print axioms subgroupIndex_pos
#print axioms subgroupIndex_dvd_of_le
#print axioms subgroupIndex_kills
#print axioms prime_dvd_jointIndex_iff_card
#print axioms realized_cyclic_iff_class
#print axioms classIndex_dvd_jointIndex
#print axioms lcm_classIndices_dvd_jointIndex
#print axioms finite_cyclic_subgroup
#print axioms jointIndex_cyclic_eq
#print axioms jointTowerIndex
#print axioms jointTowerIndex_pos
#print axioms jointTowerIndex_dvd
#print axioms jointTowerIndex_mono
#print axioms stable_jointTower_annihilator
#print axioms sha_finite_iff_uniform_jointTowerIndex
#print axioms sha_finite_iff_stable_jointTowerIndex
end ATK.BSDShaJointIndexStabilization

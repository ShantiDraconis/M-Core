import ATK.BSDShaJointOrbitDivisor20261231
import ATK.BSDShaCyclicBasisSplitting20261231

/-! Assemble the complete simultaneous affine orbit partition using only
the cyclic generators of an actual finite subgroup of Sha, not all its
elements. This gives a square-divisibility result for the joint index. -/
namespace ATK.BSDShaSubgroupJointIndex
open Classical Field WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaJointOrbitDivisor
open ATK.BSDEllipticSelmerUnconditional ATK.FiniteTorsionLayers
open scoped BigOperators
set_option maxHeartbeats 1000000

def SubgroupDegreeRealized (E : WeierstrassCurve ℚ) (A : AddSubgroup (sha E)) (d : ℕ) : Prop :=
  ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
    FiniteDimensional ℚ L ∧ Module.finrank ℚ L=d ∧
    ∀ a : sha E, a ∈ A → ∃ f : cociclos E,
      QuotientAddGroup.mk' (cobordos E) f=a.val ∧
      ∀ σ ∈ L.fixingSubgroup,
        (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ=0

/-- Exact sum of simultaneous arithmetic splitting degrees = |A|²
for the original finite Sha subgroup. -/
theorem subgroup_degree_partition (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (A : AddSubgroup (sha E)) [Finite A] :
    ∃ (J : Type) (_ : Fintype J) (d : J → ℕ),
      (∀ j, SubgroupDegreeRealized E A (d j)) ∧ (∑ j, d j)=(Nat.card A)^2 := by
  classical
  obtain ⟨I,hI,m,hm,⟨e₀⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  letI : Fintype I := hI
  letI (i : I) : NeZero (m i) := ⟨by have := hm i; omega⟩
  let e : A ≃+ ((i : I) → ZMod (m i)) := e₀.trans (DirectSum.addEquivProd _)
  let b (i : I) : A := e.symm (Pi.single i 1)
  have hkill (i : I) : m i • b i = 0 := by
    apply e.injective
    rw [map_nsmul,map_zero]
    change m i • e (e.symm (Pi.single i 1)) = 0
    rw [AddEquiv.apply_symm_apply]
    funext j
    by_cases hij : i=j
    · subst j
      simp [nsmul_eq_mul]
    · simp [Pi.single_eq_of_ne (Ne.symm hij)]
  obtain ⟨J,hJ,d,hd,hsum⟩ := joint_degree_partition E m
    (fun i => by have := hm i; omega) (fun i => (b i).val)
    (fun i => congrArg Subtype.val (hkill i))
  letI : Fintype J := hJ
  refine ⟨J,hJ,d,?_,?_⟩
  · intro j
    obtain ⟨L,hL,hdL,hclass⟩ := hd j
    refine ⟨L,hL,hdL,?_⟩
    choose f hf hzero using hclass
    intro a ha
    let t : A := ⟨a,ha⟩
    let c (i : I) : ℕ := (e t i).val
    have hsum : ∑ i : I, c i • b i = t := by
      apply e.injective
      rw [map_sum]
      simp only [map_nsmul, b, AddEquiv.apply_symm_apply]
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp only [Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,mul_one,c,ZMod.natCast_zmod_val]
      · intro i _ hne
        simp [Pi.single_eq_of_ne hne.symm]
      · simp
    let g : cociclos E := ∑ i : I, c i • f i
    refine ⟨g,?_,?_⟩
    · let h : A →+ H1 E := (sha E).subtype.comp A.subtype
      change QuotientAddGroup.mk' (cobordos E) g = h t
      calc
        QuotientAddGroup.mk' (cobordos E) g = ∑ i : I, h (c i • b i) := by
          unfold g
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [map_nsmul,map_nsmul,hf i]
            rfl
        _ = h t := by rw [← map_sum,hsum]
    · intro σ hσ
      let ev : cociclos E →+ PontosBar E ℚ :=
        { toFun := fun f => f.val σ, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change ev g = 0
      unfold g
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_nsmul]
      change c i • (f i : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0
      rw [hzero i σ hσ,nsmul_zero]
  · have hcard : Nat.card A = ∏ i : I, m i := by
      rw [Nat.card_congr e.toEquiv,Nat.card_pi]
      simp only [Nat.card_zmod]
    rw [hsum,hcard]
    simp only [pow_two,Finset.prod_mul_distrib]

/-- Any common divisor of all simultaneous splitting field degrees is
restricted to the square of the actual finite subgroup's cardinality. -/
theorem common_subgroup_divisor_dvd_square (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (A : AddSubgroup (sha E)) [Finite A] (m : ℕ)
    (hm : ∀ d, SubgroupDegreeRealized E A d → m ∣ d) :
    m ∣ (Nat.card A)^2 := by
  obtain ⟨J,hJ,d,hd,hsum⟩ := subgroup_degree_partition E A
  letI := hJ
  rw [←hsum]
  exact Finset.dvd_sum fun j _ => hm _ (hd j)

/-- The original exact Selmer-normalized cardinal controls the simultaneous
index for the entire n-torsion layer, rather than merely one class. -/
theorem layer_joint_divisor_dvd_selmer_square (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) (m : ℕ)
    (hm : ∀ d, SubgroupDegreeRealized E (layer (sha E) n) d → m ∣ d) :
    m ∣ (Nat.card (ATK.BSDEllipticSelmerQuotient.EllipticSelmer E n) /
      (n^(ATK.LigacaoBSD.postoMW E).toNat * Nat.card (layer E.toAffine.Point n)))^2 := by
  letI : Finite (layer (sha E) n) := finite_sha_layer E n hn
  rw [←sha_layer_cardinality E n hn]
  exact common_subgroup_divisor_dvd_square E (layer (sha E) n) m hm

/-- Greatest common divisor of the actual simultaneous splitting degrees.
The finite search bound is independently proved by the joint affine
partition, not a proposed global bound. -/
noncomputable def subgroupIndex (E : WeierstrassCurve ℚ) (A : AddSubgroup (sha E)) : ℕ :=
  Nat.findGreatest (fun m => ∀ d, SubgroupDegreeRealized E A d → m ∣ d) ((Nat.card A)^2)

theorem subgroupIndex_is_common (E : WeierstrassCurve ℚ)
    (A : AddSubgroup (sha E)) [Finite A] :
    ∀ d, SubgroupDegreeRealized E A d → subgroupIndex E A ∣ d := by
  unfold subgroupIndex
  exact Nat.findGreatest_spec (P := fun m => ∀ d, SubgroupDegreeRealized E A d → m ∣ d)
    (Nat.succ_le_of_lt (pow_pos (Nat.card_pos : 0<Nat.card A) 2))
    (fun d _ => one_dvd d)

theorem subgroupIndex_dvd_square (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (A : AddSubgroup (sha E)) [Finite A] :
    subgroupIndex E A ∣ (Nat.card A)^2 :=
  common_subgroup_divisor_dvd_square E A _ (subgroupIndex_is_common E A)

theorem subgroup_common_iff_dvd_index (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (A : AddSubgroup (sha E)) [Finite A] (m : ℕ) :
    (∀ d, SubgroupDegreeRealized E A d → m ∣ d) ↔ m ∣ subgroupIndex E A := by
  refine ⟨?_,fun hm d hd => hm.trans (subgroupIndex_is_common E A d hd)⟩
  intro hm
  have hL (d : ℕ) (hd : SubgroupDegreeRealized E A d) :
      Nat.lcm m (subgroupIndex E A) ∣ d :=
    Nat.lcm_dvd (hm d hd) (subgroupIndex_is_common E A d hd)
  have hD := common_subgroup_divisor_dvd_square E A _ hL
  have hle := Nat.le_findGreatest (P := fun k => ∀ d, SubgroupDegreeRealized E A d → k ∣ d)
    (Nat.le_of_dvd (pow_pos (Nat.card_pos : 0<Nat.card A) 2) hD) hL
  change Nat.lcm m (subgroupIndex E A) ≤ subgroupIndex E A at hle
  have hpos : 0<Nat.lcm m (subgroupIndex E A) := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0,Nat.zero_dvd] at hD
    exact (pow_ne_zero 2 (Nat.card_pos : 0<Nat.card A).ne') hD
  have he := le_antisymm hle (Nat.le_of_dvd hpos (Nat.dvd_lcm_right _ _))
  have hd := Nat.dvd_lcm_left m (subgroupIndex E A)
  rwa [he] at hd

/-- The simultaneous index is divisible by every actual class period,
by the original corestriction producer, not by a cardinal guess. -/
theorem period_dvd_subgroupIndex (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (A : AddSubgroup (sha E)) [Finite A] (a : sha E) (ha : a ∈ A) :
    addOrderOf a ∣ subgroupIndex E A := by
  apply (subgroup_common_iff_dvd_index E A _).mp
  intro d hd
  obtain ⟨L,hL,hd,hall⟩ := hd
  letI := hL
  obtain ⟨f,hf,hzero⟩ := hall a ha
  rw [←hd]
  exact ATK.BSDShaRelativeDegree.sha_order_dvd_splitting_degree E L a f hf 0
    (fun σ hσ => by simpa using hzero σ hσ)

/-- The exact lcm of all class periods, i.e. the finite subgroup
exponent, divides the simultaneous arithmetic index. -/
theorem subgroup_exponent_dvd_index (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (A : AddSubgroup (sha E)) [Fintype A] :
    Finset.univ.lcm (fun a : A => addOrderOf a.val) ∣ subgroupIndex E A := by
  exact Finset.lcm_dvd (fun a _ => period_dvd_subgroupIndex E A a.val a.property)

/-- The true joint index of the prime layer is a power of precisely the
relevant prime, with exponent bounded by twice the intrinsic layer dimension. -/
theorem prime_layer_index_power (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    ∃ k ≤ 2 * ATK.BSDEllipticUniversalTorsionCardinality.primeRank (sha E) p,
      subgroupIndex E (layer (sha E) p)=p^k := by
  letI : Finite (layer (sha E) p) := finite_sha_layer E p hp.pos
  have h := subgroupIndex_dvd_square E (layer (sha E) p)
  rw [ATK.BSDEllipticUniversalTorsionCardinality.card_prime_layer (sha E) p hp
    (finite_sha_layer E p hp.pos),←pow_mul,Nat.mul_comm _ 2] at h
  exact (Nat.dvd_prime_pow hp).mp h

set_option pp.fullNames true
#print axioms SubgroupDegreeRealized
#print axioms subgroup_degree_partition
#print axioms common_subgroup_divisor_dvd_square
#print axioms layer_joint_divisor_dvd_selmer_square
#print axioms subgroupIndex
#print axioms subgroupIndex_is_common
#print axioms subgroupIndex_dvd_square
#print axioms subgroup_common_iff_dvd_index
#print axioms period_dvd_subgroupIndex
#print axioms subgroup_exponent_dvd_index
#print axioms prime_layer_index_power
end ATK.BSDShaSubgroupJointIndex

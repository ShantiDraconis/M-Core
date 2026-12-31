import ATK.BSDShaRankStabilization20261230
import ATK.BSDEllipticSelmerUnconditional20261230
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.EpiMono

open Classical
open ATK.FiniteTorsionLayers ATK.BSDShaPrimaryStructure
open ATK.BSDShaPrimaryQuotients ATK.BSDShaLayerDimensions
namespace ATK.BSDShaPersistentPrimary
variable (G : Type*) [AddCommGroup G]

/-- The entire coherent p-divisibility condition, not merely membership in
one finite p-primary layer. -/
def InfinitePDepth (p : ℕ) (x : G) : Prop := ∀ k : ℕ, ∃ y : G, p^k • y = x

theorem depth_antitone {p : ℕ} {x : G} {a b : ℕ} (hab : a ≤ b)
    (h : ∃ y : G, p^b • y = x) : ∃ y : G, p^a • y = x := by
  obtain ⟨y,hy⟩ := h
  refine ⟨p^(b-a) • y,?_⟩
  rw [←mul_nsmul,←pow_add,show b-a+a=b by omega,hy]

/-- A preimage of an infinitely deep element can be chosen to remain
infinitely deep. The finite p-fibre is the compact space; arbitrary
levelwise witnesses are not confused with a coherent tower. -/
theorem infinite_depth_p_preimage (p : ℕ) (hf : Finite (layer G p))
    {x : G} (hx : InfinitePDepth G p x) :
    ∃ y : G, p • y=x ∧ InfinitePDepth G p y := by
  obtain ⟨y0,hy0⟩ := hx 1
  have hy : p • y0=x := by simpa using hy0
  let F := {y : G // p • y=x}
  let f : F → layer G p := fun y => ⟨y.val-y0, by
    change p • (y.val-y0)=0
    rw [nsmul_sub,y.property,hy,sub_self]⟩
  letI : Finite F := Finite.of_injective f (fun a b hab => by
    apply Subtype.ext
    have hh := congrArg (fun z : layer G p => z.val) hab
    exact sub_left_inj.mp hh)
  letI : TopologicalSpace F := ⊥
  letI : DiscreteTopology F := ⟨rfl⟩
  let S : ℕ → Set F := fun k => {y | ∃ z : G, p^k • z=y.val}
  have hS (k : ℕ) : (S k).Nonempty := by
    obtain ⟨z,hz⟩ := hx (k+1)
    refine ⟨⟨p^k • z,?_⟩,z,rfl⟩
    rw [←mul_nsmul,←pow_succ,hz]
  have hclosed (k : ℕ) : IsClosed (S k) := isClosed_discrete _
  have hfin (s : Finset ℕ) : (⋂ k ∈ s, S k).Nonempty := by
    obtain ⟨y,hy'⟩ := hS (s.sup id)
    refine ⟨y,Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun hk => ?_⟩
    exact depth_antitone G (Finset.le_sup (f:=id) hk) hy'
  obtain ⟨y,hy'⟩ := CompactSpace.iInter_nonempty hclosed hfin
  exact ⟨y.val,y.property,fun k => Set.mem_iInter.mp hy' k⟩

/-- The persistent p-primary subgroup of the actual abelian group. -/
def persistentPrimary (p : ℕ) : AddSubgroup G where
  carrier := {x | (∃ r : ℕ, p^r • x=0) ∧ InfinitePDepth G p x}
  zero_mem' := ⟨⟨0,by simp⟩,fun k => ⟨0,by simp⟩⟩
  add_mem' := by
    rintro x y ⟨⟨r,hr⟩,hx⟩ ⟨⟨s,hs⟩,hy⟩
    refine ⟨⟨r+s,?_⟩,?_⟩
    · rw [nsmul_add]
      have hx' : p^(r+s) • x=0 := by rw [pow_add,mul_nsmul,hr,nsmul_zero]
      have hy' : p^(r+s) • y=0 := by rw [add_comm,pow_add,mul_nsmul,hs,nsmul_zero]
      rw [hx',hy',add_zero]
    · intro k
      obtain ⟨a,ha⟩ := hx k
      obtain ⟨b,hb⟩ := hy k
      exact ⟨a+b,by rw [nsmul_add,ha,hb]⟩
  neg_mem' := by
    rintro x ⟨⟨r,hr⟩,hx⟩
    refine ⟨⟨r,by rw [smul_neg,hr,neg_zero]⟩,?_⟩
    intro k
    obtain ⟨a,ha⟩ := hx k
    exact ⟨-a,by rw [smul_neg,ha]⟩

/-- Multiplication by p on the persistent subgroup is genuinely onto. -/
theorem persistentPrimary_p_surjective (p : ℕ) (hf : Finite (layer G p)) :
    Function.Surjective (fun y : persistentPrimary G p => p • y) := by
  intro x
  obtain ⟨y,hy,hdepth⟩ := infinite_depth_p_preimage G p hf x.property.2
  obtain ⟨r,hr⟩ := x.property.1
  have ht : p^(r+1) • y=0 := by rw [pow_succ',mul_nsmul,hy,hr]
  exact ⟨⟨y,⟨⟨r+1,ht⟩,hdepth⟩⟩,Subtype.ext hy⟩

/-- A coherent tower above a nonzero p-torsion element of infinite depth.
The exact last nonzero multiple at each stage is preserved. -/
theorem persistent_tower (p : ℕ) (hf : Finite (layer G p))
    {x : G} (hpx : p • x=0) (hx : InfinitePDepth G p x) :
    ∃ a : ℕ → G, a 0=x ∧ (∀ k, p • a (k+1)=a k) ∧
      (∀ k, p^k • a k=x) ∧ (∀ k, p^(k+1) • a k=0) := by
  let x0 : persistentPrimary G p := ⟨x,⟨⟨1,by simpa using hpx⟩,hx⟩⟩
  let f := Function.surjInv (persistentPrimary_p_surjective G p hf)
  let a' : ℕ → persistentPrimary G p := fun k => f^[k] x0
  have hs (k : ℕ) : p • a' (k+1)=a' k := by
    unfold a'
    rw [Function.iterate_succ_apply']
    exact Function.rightInverse_surjInv (persistentPrimary_p_surjective G p hf) _
  let a : ℕ → G := fun k => (a' k).val
  have ha0 : a 0=x := rfl
  have hstep (k : ℕ) : p • a (k+1)=a k := congrArg Subtype.val (hs k)
  have hpow (k : ℕ) : p^k • a k=x := by
    induction k with
    | zero => simpa using ha0
    | succ k ih => rw [pow_succ',mul_nsmul,hstep,ih]
  refine ⟨a,ha0,hstep,hpow,fun k=>?_⟩
  rw [pow_succ,mul_nsmul,hpow,hpx]

theorem tower_implies_infinite_depth (p : ℕ) (a : ℕ → G)
    (ha : ∀ k, p • a (k+1)=a k) : InfinitePDepth G p (a 0) := by
  intro k
  refine ⟨a k,?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_nsmul,ha,ih]


/-- An element of the first p-layer is persistently in all successive images
exactly when it has all p-power roots in the original group. -/
theorem imageLayer_all_iff_depth (p : ℕ) (x : layer G p) :
    (∀ k, x ∈ imageLayer G p k) ↔ InfinitePDepth G p x.val := by
  constructor
  · intro h k
    obtain ⟨y,hy⟩ := h k
    exact ⟨y.val, congrArg (fun z : layer G p => z.val) hy⟩
  · intro h k
    obtain ⟨y,hy⟩ := h k
    refine ⟨⟨y,?_⟩,Subtype.ext hy⟩
    change p^(k+1) • y=0
    rw [pow_succ,mul_nsmul,hy]
    exact x.property

/-- After rank stabilization the actual image subgroups, not merely their
cardinalities, coincide. -/
theorem imageLayer_stable_eq (p K d : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hstable : ∀ k ≥ K, imageRank G p k=d)
    {k : ℕ} (hk : K ≤ k) : imageLayer G p k = imageLayer G p K := by
  letI : Finite (layer G p) := hf
  have hanti : Antitone (imageLayer G p) :=
    antitone_nat_of_succ_le (imageLayer_succ_le G p)
  apply SetLike.ext'
  apply Set.eq_of_subset_of_ncard_le (hanti hk)
  change Nat.card (imageLayer G p K) ≤ Nat.card (imageLayer G p k)
  rw [card_image_pow_rank G p K hp hf,card_image_pow_rank G p k hp hf,hstable K le_rfl,hstable k hk]

/-- Stable first-layer image identifies precisely the p-torsion in the
persistent p-primary component. -/
theorem imageLayer_stable_iff_depth (p K d : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hstable : ∀ k ≥ K, imageRank G p k=d)
    (x : layer G p) : x ∈ imageLayer G p K ↔ InfinitePDepth G p x.val := by
  rw [← imageLayer_all_iff_depth]
  constructor
  · intro hx k
    by_cases hk : K ≤ k
    · rwa [imageLayer_stable_eq G p K d hp hf hstable hk]
    · exact (antitone_nat_of_succ_le (imageLayer_succ_le G p) (le_of_not_ge hk)) hx
  · exact fun h => h K

/-- A positive stabilized rank is equivalent to existence of a single
nonzero coherent tower in the original group. The tower obeys exact orders
p^(k+1), not just upper bounds on their orders. -/
theorem positive_stable_rank_iff_exact_tower (p K d : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hstable : ∀ k ≥ K, imageRank G p k=d) :
    0<d ↔ ∃ a : ℕ → G, a 0 ≠ 0 ∧ (∀ k,p • a (k+1)=a k) ∧
      ∀ k, addOrderOf (a k)=p^(k+1) := by
  constructor
  · intro hd
    have hc : Nat.card (imageLayer G p K)>1 := by
      rw [card_image_pow_rank G p K hp hf,hstable K le_rfl]
      exact one_lt_pow₀ hp.one_lt hd.ne'
    have hnt : Nontrivial (imageLayer G p K) := by
      rcases subsingleton_or_nontrivial (imageLayer G p K) with hs | hn
      · letI := hs
        have he : Nat.card (imageLayer G p K)=1 := Nat.card_unique
        rw [he] at hc
        exact (lt_irrefl _ hc).elim
      · exact hn
    obtain ⟨x,hx⟩ := exists_ne (0 : imageLayer G p K)
    have hx0 : x.val.val ≠ 0 := by
      intro he
      apply hx
      exact Subtype.ext (Subtype.ext he)
    have hdepth := (imageLayer_stable_iff_depth G p K d hp hf hstable x.val).1 x.property
    obtain ⟨a,ha0,hstep,hpow,hkill⟩ := persistent_tower G p hf x.val.property hdepth
    refine ⟨a,by simpa [ha0] using hx0,hstep,fun k=>?_⟩
    obtain ⟨j,hj,hord⟩ := (Nat.dvd_prime_pow hp).1 ((addOrderOf_dvd_iff_nsmul_eq_zero).2 (hkill k))
    rw [hord]
    by_contra hne
    have hjk : j≤k := by
      have hji : j ≠ k+1 := by
        intro he
        exact hne (congrArg (fun t : ℕ => p^t) he)
      omega
    have hdiv : addOrderOf (a k) ∣ p^k := by
      rw [hord,Nat.pow_dvd_pow_iff_le_right hp.one_lt]
      exact hjk
    exact hx0 ((hpow k).symm.trans ((addOrderOf_dvd_iff_nsmul_eq_zero).1 hdiv))
  · rintro ⟨a,ha,hstep,hord⟩
    have hp0 : p • a 0=0 := by
      have h := addOrderOf_nsmul_eq_zero (a 0)
      rw [hord 0] at h
      simpa using h
    let x : layer G p := ⟨a 0,hp0⟩
    have hx := (imageLayer_stable_iff_depth G p K d hp hf hstable x).2
      (tower_implies_infinite_depth G p a hstep)
    by_contra! hn
    have hd : d=0 := by omega
    have hc : Nat.card (imageLayer G p K)=1 := by
      rw [card_image_pow_rank G p K hp hf,hstable K le_rfl,hd,pow_zero]
    have hs := (Nat.card_eq_one_iff_unique.1 hc).1
    have he : (⟨x,hx⟩ : imageLayer G p K)=0 := hs.allEq _ _
    exact ha (congrArg (fun z : imageLayer G p K => z.val.val) he)


/-- Each p-power multiplication on the persistent primary component is onto. -/
theorem persistentPrimary_pow_surjective (p : ℕ) (hf : Finite (layer G p)) (k : ℕ) :
    Function.Surjective (fun y : persistentPrimary G p => p^k • y) := by
  induction k with
  | zero => intro x; exact ⟨x,by simp⟩
  | succ k ih =>
    intro x
    obtain ⟨y,hy⟩ := ih x
    obtain ⟨z,hz⟩ := persistentPrimary_p_surjective G p hf y
    change p^k • y=x at hy
    change p • z=y at hz
    refine ⟨z,?_⟩
    change p^(k+1) • z=x
    rw [pow_succ',mul_nsmul,hz,hy]

/-- Exact bounded-plus-persistent decomposition. Once the actual ranks
stabilize at level K, every p-primary element is a sum of a persistent
p-primary element and one killed by p^K. This is a structural consequence,
not just an equivalent restatement of finite cardinal growth. -/
theorem primary_bounded_plus_persistent (p K d : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hstable : ∀ k ≥ K, imageRank G p k=d)
    (x : G) (hx : ∃ r : ℕ, p^r • x=0) :
    ∃ (y : persistentPrimary G p) (z : layer G (p^K)), x=y.val+z.val := by
  obtain ⟨r,hr⟩ := hx
  induction r generalizing x with
  | zero =>
    have hzero : x=0 := by simpa using hr
    exact ⟨0,0,by simpa using hzero⟩
  | succ k ih =>
    by_cases hk : k<K
    · have hdiv : p^(k+1) ∣ p^K := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).2 (by omega)
      have hkill := (addOrderOf_dvd_iff_nsmul_eq_zero).1 (((addOrderOf_dvd_iff_nsmul_eq_zero).2 hr).trans hdiv)
      exact ⟨0,⟨x,hkill⟩,by simp⟩
    · have hK : K ≤ k := le_of_not_gt hk
      let a : layer G p := successiveMap G p k ⟨x,hr⟩
      have ha : a ∈ imageLayer G p k := ⟨⟨x,hr⟩,rfl⟩
      rw [imageLayer_stable_eq G p K d hp hf hstable hK] at ha
      have hdepth := (imageLayer_stable_iff_depth G p K d hp hf hstable a).1 ha
      have ha0 : p • a.val=0 := a.property
      let t : persistentPrimary G p := ⟨a.val,⟨⟨1,by simpa only [pow_one] using ha0⟩,hdepth⟩⟩
      obtain ⟨y,hy⟩ := persistentPrimary_pow_surjective G p hf k t
      have hy' : p^k • y.val = p^k • x := congrArg Subtype.val hy
      have hdiff : p^k • (x-y.val)=0 := by rw [nsmul_sub,hy',sub_self]
      obtain ⟨u,z,hz⟩ := ih (x-y.val) hdiff
      refine ⟨u+y,z,?_⟩
      change x=u.val+y.val+z.val
      rw [show x=(x-y.val)+y.val by abel,hz]
      abel

/-- The p-primary subgroup of the ambient abelian group. -/
def primaryComponent (p : ℕ) : AddSubgroup G where
  carrier := {x | ∃ r : ℕ, p^r • x=0}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨r,hr⟩ ⟨s,hs⟩
    refine ⟨r+s,?_⟩
    rw [nsmul_add]
    have hx' : p^(r+s) • x=0 := by rw [pow_add,mul_nsmul,hr,nsmul_zero]
    have hy' : p^(r+s) • y=0 := by rw [add_comm,pow_add,mul_nsmul,hs,nsmul_zero]
    rw [hx',hy',add_zero]
  neg_mem' := by
    rintro x ⟨r,hr⟩
    exact ⟨r,by rw [smul_neg,hr,neg_zero]⟩

abbrev persistentInPrimary (p : ℕ) : AddSubgroup (primaryComponent G p) :=
  (persistentPrimary G p).comap (primaryComponent G p).subtype

abbrev reducedPrimary (p : ℕ) := (primaryComponent G p) ⧸ persistentInPrimary G p

/-- All of the primary component modulo the actual persistent subgroup
has representatives in one bounded finite layer. -/
def reducedPrimaryMap (p K : ℕ) : layer G (p^K) →+ reducedPrimary G p :=
  (QuotientAddGroup.mk' (persistentInPrimary G p)).comp
    {toFun := fun z => ⟨z.val,⟨K,z.property⟩⟩
     map_zero' := rfl
     map_add' := fun a b => rfl}

theorem reducedPrimaryMap_surjective (p K d : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hstable : ∀ k ≥ K, imageRank G p k=d) :
    Function.Surjective (reducedPrimaryMap G p K) := by
  intro q
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨y,z,hxz⟩ := primary_bounded_plus_persistent G p K d hp hf hstable x.val x.property
  refine ⟨z,?_⟩
  apply QuotientAddGroup.eq.mpr
  change (-z.val+x.val) ∈ persistentPrimary G p
  rw [hxz,show -z.val+(y.val+z.val) = y.val by abel]
  exact y.property

/-- Genuine finiteness of the reduced primary quotient, plus a bound on
its exact cardinality by the stabilized layer. No claim that its persistent
divisible component vanishes. -/
theorem finite_reduced_primary (p K d : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hstable : ∀ k ≥ K, imageRank G p k=d) :
    Finite (reducedPrimary G p) ∧ Nat.card (reducedPrimary G p) ≤ Nat.card (layer G (p^K)) := by
  have hfp (k : ℕ) : Finite (layer G (p^k)) := by
    induction k with
    | zero =>
      rw [pow_zero]
      letI : Subsingleton (layer G 1) := ⟨fun a b => by
        apply Subtype.ext
        have ha : 1 • a.val=0 := a.property
        have hb : 1 • b.val=0 := b.property
        simpa only [one_nsmul] using ha.trans hb.symm⟩
      infer_instance
    | succ k ih =>
      rw [pow_succ]
      exact finite_layer_mul G (p^k) p ih hf
  letI : Finite (layer G (p^K)) := hfp K
  have hsurj := reducedPrimaryMap_surjective G p K d hp hf hstable
  exact ⟨Finite.of_surjective _ hsurj,Nat.card_le_card_of_surjective _ hsurj⟩


/-- The persistent p-primary component is divisible by every positive integer,
not only by p. Coprime divisibility uses an actual Bézout identity inside
the primary group. -/
theorem persistentPrimary_nat_surjective (p : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (n : ℕ) (hn : n ≠ 0) :
    Function.Surjective (fun y : persistentPrimary G p => n • y) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x
    by_cases hpn : p ∣ n
    · obtain ⟨m,hm⟩ := hpn
      have hm0 : m≠0 := by intro he; apply hn; rw [hm,he,mul_zero]
      have hmn : m<n := by rw [hm]; nlinarith [hp.one_lt,Nat.pos_of_ne_zero hm0]
      obtain ⟨y,hy⟩ := ih m hmn hm0 x
      obtain ⟨z,hz⟩ := persistentPrimary_p_surjective G p hf y
      refine ⟨z,?_⟩
      change n • z=x
      change m • y=x at hy
      change p • z=y at hz
      rw [hm,mul_nsmul,hz,hy]
    · obtain ⟨r,hr⟩ := x.property.1
      have hkill : p^r • x=0 := Subtype.ext hr
      have hcop : n.Coprime (p^r) := ((hp.coprime_iff_not_dvd).2 hpn).symm.pow_right r
      have hbez := Nat.gcd_eq_gcd_ab n (p^r)
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      let a := n.gcdA (p^r)
      let b := n.gcdB (p^r)
      have hbe : (1:ℤ)= (n:ℤ)*a+(p^r:ℕ)*b := hbez
      refine ⟨a • x,?_⟩
      change n • (a • x)=x
      rw [← natCast_zsmul,← mul_zsmul]
      have hzero : ((p^r:ℕ):ℤ) • x=0 := by rwa [natCast_zsmul]
      calc
        ((n:ℤ)*a) • x = (((n:ℤ)*a + ((p^r:ℕ):ℤ)*b)) • x := by
          rw [add_zsmul,mul_comm ((p^r:ℕ):ℤ) b,mul_zsmul x b ((p^r:ℕ):ℤ),hzero,smul_zero,add_zero]
        _ = x := by rw [← hbe,one_zsmul]

/-- Actual additive retraction onto the persistent p-primary subgroup, using
its established divisibility and the injectivity theorem for abelian groups. -/
theorem persistentPrimary_retraction (p : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) :
    ∃ r : G →+ persistentPrimary G p, ∀ x : persistentPrimary G p, r x.val=x := by
  classical
  let D := persistentPrimary G p
  letI : DivisibleBy D ℕ := divisibleByOfSMulRightSurj D ℕ
    (fun {n} hn => persistentPrimary_nat_surjective G p hp hf n hn)
  letI : DivisibleBy D ℤ := AddGroup.divisibleByIntOfDivisibleByNat D
  let f := AddCommGrpCat.ofHom D.subtype
  letI : CategoryTheory.Mono f := (AddCommGrpCat.mono_iff_injective f).2 Subtype.val_injective
  let g := CategoryTheory.Injective.factorThru (CategoryTheory.CategoryStruct.id (AddCommGrpCat.of D)) f
  refine ⟨g.hom,?_⟩
  intro x
  have he := CategoryTheory.Injective.comp_factorThru (CategoryTheory.CategoryStruct.id (AddCommGrpCat.of D)) f
  have hh := congrArg (fun h => h.hom x) he
  exact hh

/-- The genuine reduced direct-summand complement is killed by p^K.
Thus no unbounded primary behaviour remains outside the divisible subgroup. -/
theorem reduced_complement_bounded (p K d : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hstable : ∀ k ≥ K, imageRank G p k=d)
    (r : G →+ persistentPrimary G p) (hr : ∀ x : persistentPrimary G p, r x.val=x)
    {x : G} (hx : x ∈ primaryComponent G p) (hrx : r x=0) :
    p^K • x=0 := by
  obtain ⟨y,z,hxz⟩ := primary_bounded_plus_persistent G p K d hp hf hstable x hx
  have h0 := congrArg r hxz
  rw [hrx,map_add,hr] at h0
  have hy : y= -(r z.val) := eq_neg_of_add_eq_zero_left h0.symm
  have hz0 : p^K • z.val=0 := z.property
  have hy0 : p^K • y=0 := by
    rw [hy,smul_neg,←map_nsmul,hz0,map_zero,neg_zero]
  rw [hxz,nsmul_add,show p^K • y.val=0 from congrArg Subtype.val hy0,hz0,zero_add]

theorem finite_primary_complement (p K d : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hstable : ∀ k ≥ K, imageRank G p k=d)
    (r : G →+ persistentPrimary G p) (hr : ∀ x : persistentPrimary G p, r x.val=x) :
    Finite (primaryComponent G p ⊓ r.ker : AddSubgroup G) := by
  have hfp (k : ℕ) : Finite (layer G (p^k)) := by
    induction k with
    | zero =>
      rw [pow_zero]
      letI : Subsingleton (layer G 1) := ⟨fun a b => by
        apply Subtype.ext
        have ha : 1 • a.val=0 := a.property
        have hb : 1 • b.val=0 := b.property
        simpa only [one_nsmul] using ha.trans hb.symm⟩
      infer_instance
    | succ k ih =>
      rw [pow_succ]
      exact finite_layer_mul G (p^k) p ih hf
  letI : Finite (layer G (p^K)) := hfp K
  exact Finite.of_injective (fun x : (primaryComponent G p ⊓ r.ker : AddSubgroup G) =>
    (⟨x.val,reduced_complement_bounded G p K d hp hf hstable r hr x.property.1 x.property.2⟩ : layer G (p^K)))
    (fun x y h => Subtype.ext (congrArg (fun z : layer G (p^K) => z.val) h))


/-- Actual direct product equivalence induced by the retraction; the two
components and original ambient coordinates remain recoverable. -/
def primarySplitEquiv (p : ℕ) (r : G →+ persistentPrimary G p)
    (hr : ∀ x : persistentPrimary G p, r x.val=x) :
    primaryComponent G p ≃+
      persistentPrimary G p × (primaryComponent G p ⊓ r.ker : AddSubgroup G) where
  toFun x := (r x.val, ⟨x.val-(r x.val).val, by
    constructor
    · exact (primaryComponent G p).sub_mem x.property (r x.val).property.1
    · change r (x.val-(r x.val).val)=0
      rw [map_sub,hr,sub_self]⟩)
  invFun x := ⟨x.1.val+x.2.val,(primaryComponent G p).add_mem x.1.property.1 x.2.property.1⟩
  left_inv x := by
    apply Subtype.ext
    change (r x.val).val+(x.val-(r x.val).val)=x.val
    abel
  right_inv x := by
    have h2 : r x.2.val=0 := x.2.property.2
    have h : r (x.1.val+x.2.val)=x.1 := by rw [map_add,hr,h2,add_zero]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change x.1.val+x.2.val-(r (x.1.val+x.2.val)).val=x.2.val
      rw [h]
      abel
  map_add' x y := by
    apply Prod.ext
    · exact map_add r x.val y.val
    · apply Subtype.ext
      change x.val+y.val-(r (x.val+y.val)).val =
        (x.val-(r x.val).val)+(y.val-(r y.val).val)
      rw [map_add]
      change x.val+y.val-((r x.val).val+(r y.val).val)= _
      abel

open ATK.BSDRefinada ATK.BSDEllipticSelmerUnconditional WeierstrassCurve

/-- Unconditional direct splitting of the actual Sha p-primary component,
with a finite complement and a completely characterized persistent factor. -/
theorem sha_primary_split (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    ∃ (r : sha E →+ persistentPrimary (sha E) p),
      (∀ x : persistentPrimary (sha E) p, r x.val=x) ∧
      Finite (primaryComponent (sha E) p ⊓ r.ker : AddSubgroup (sha E)) ∧
      Nonempty (primaryComponent (sha E) p ≃+
        persistentPrimary (sha E) p × (primaryComponent (sha E) p ⊓ r.ker : AddSubgroup (sha E))) := by
  have hf := finite_sha_layer E p hp.pos
  obtain ⟨K,d,hstable⟩ := sha_primary_rank_stabilizes E p hp
  obtain ⟨r,hr⟩ := persistentPrimary_retraction (sha E) p hp hf
  exact ⟨r,hr,finite_primary_complement (sha E) p K d hp hf hstable r hr,
    ⟨primarySplitEquiv (sha E) p r hr⟩⟩

/-- The actual reduced Sha p-primary quotient is finite unconditionally;
the persistent factor is not asserted to vanish. -/
theorem sha_reduced_primary_finite (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) : Finite (reducedPrimary (sha E) p) := by
  obtain ⟨K,d,hstable⟩ := sha_primary_rank_stabilizes E p hp
  exact (finite_reduced_primary (sha E) p K d hp (finite_sha_layer E p hp.pos) hstable).1

#print axioms primarySplitEquiv
#print axioms sha_primary_split
#print axioms sha_reduced_primary_finite

#print axioms persistentPrimary_nat_surjective
#print axioms persistentPrimary_retraction
#print axioms reduced_complement_bounded
#print axioms finite_primary_complement

#print axioms persistentPrimary_pow_surjective
#print axioms primary_bounded_plus_persistent
#print axioms reducedPrimaryMap_surjective
#print axioms finite_reduced_primary

#print axioms imageLayer_all_iff_depth
#print axioms imageLayer_stable_eq
#print axioms imageLayer_stable_iff_depth
#print axioms positive_stable_rank_iff_exact_tower

#print axioms infinite_depth_p_preimage
#print axioms persistentPrimary_p_surjective
#print axioms persistent_tower
#print axioms tower_implies_infinite_depth
end ATK.BSDShaPersistentPrimary

import ATK.BSDShaPersistentPrimary20261231
import ATK.LEGIShaExactPrimeSpectrum20261230
open Classical
namespace ATK.LEGIShaPersistentCardinality
open ATK.FiniteTorsionLayers ATK.BSDShaPrimaryStructure ATK.BSDShaLayerDimensions
open ATK.BSDShaPrimaryQuotients ATK.BSDShaPersistentPrimary
variable (G : Type*) [AddCommGroup G]

/-- A persistent direction is not encoded merely by a scalar rank:
its actual p-torsion coordinates are exactly the stabilized image. -/
noncomputable def persistentFirstLayerEquiv (p K d : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hs : ∀k≥K, imageRank G p k=d) :
    layer (persistentPrimary G p) p ≃ imageLayer G p K where
  toFun x := by
    have hx : p • x.val.val=0 := congrArg Subtype.val x.property
    let y : layer G p := ⟨x.val.val,hx⟩
    exact ⟨y,(imageLayer_stable_iff_depth G p K d hp hf hs y).mpr x.val.property.2⟩
  invFun x := by
    have hx := (imageLayer_stable_iff_depth G p K d hp hf hs x.val).mp x.property
    have hxkill : p • x.val.val=0 := x.val.property
    let y : persistentPrimary G p := ⟨x.val.val,⟨⟨1,by simpa only [pow_one] using hxkill⟩,hx⟩⟩
    exact ⟨y,Subtype.ext x.val.property⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; apply Subtype.ext; rfl

theorem persistent_first_card (p K d : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hs : ∀k≥K, imageRank G p k=d) :
    Nat.card (layer (persistentPrimary G p) p)=p^d := by
  rw [Nat.card_congr (persistentFirstLayerEquiv G p K d hp hf hs),
    card_image_pow_rank G p K hp hf,hs K le_rfl]

theorem persistent_successive_surjective (p k : ℕ) (hf : Finite (layer G p)) :
    Function.Surjective (successiveMap (persistentPrimary G p) p k) := by
  intro x
  obtain ⟨y,hy⟩ := persistentPrimary_pow_surjective G p hf k x.val
  change p^k • y=x.val at hy
  have hykill : p^(k+1) • y=0 := by
    rw [pow_succ,mul_nsmul,hy]
    exact x.property
  exact ⟨⟨y,hykill⟩,Subtype.ext hy⟩

/-- In the actual infinitely divisible component all successive layers have
the same exact cardinality, and their accumulated cardinal is its power. -/
theorem persistent_layer_card (p K d n : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hs : ∀k≥K, imageRank G p k=d) :
    Nat.card (layer (persistentPrimary G p) (p^n))=p^(d*n) := by
  let D := persistentPrimary G p
  induction n with
  | zero =>
    simp only [pow_zero,mul_zero]
    letI : Unique (layer D 1) := ⟨⟨0⟩,fun x => Subtype.ext (by
      change x.val=(0:D)
      have hh : 1 • x.val=0 := x.property
      simpa only [one_nsmul] using hh)⟩
    simp
  | succ n ih =>
    rw [successive_card_identity D p n,ih]
    have hsurj := persistent_successive_surjective G p n hf
    have htop : imageLayer D p n=⊤ :=
      AddMonoidHom.range_eq_top.mpr hsurj
    have hc : Nat.card (imageLayer D p n)=Nat.card (layer D p) := by
      rw [htop]
      exact Nat.card_congr (AddSubgroup.topEquiv.toEquiv)
    rw [hc,persistent_first_card G p K d hp hf hs,Nat.mul_succ,pow_add]

open ATK.BSDRefinada ATK.BSDEllipticSelmerUnconditional
theorem sha_persistent_exact_growth (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p K d n : ℕ) (hp : p.Prime) (hs : ∀k≥K, imageRank (sha E) p k=d) :
    Nat.card (layer (persistentPrimary (sha E) p) (p^n))=p^(d*n) :=
  persistent_layer_card (sha E) p K d n hp (finite_sha_layer E p hp.pos) hs

section Factor
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def layerEquivOfAddEquiv (e : A ≃+ B) (n : ℕ) : layer A n ≃ layer B n where
  toFun x := ⟨e x.val,by
    change n • e x.val=0
    rw [←map_nsmul,show n • x.val=0 from x.property,map_zero]⟩
  invFun y := ⟨e.symm y.val,by
    change n • e.symm y.val=0
    rw [←map_nsmul,show n • y.val=0 from y.property,map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

def layerProdEquiv (n : ℕ) : layer (A × B) n ≃ layer A n × layer B n where
  toFun x := (⟨x.val.1,congrArg Prod.fst x.property⟩,⟨x.val.2,congrArg Prod.snd x.property⟩)
  invFun x := ⟨(x.1.val,x.2.val),Prod.ext x.1.property x.2.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
end Factor

def layerPrimaryEquiv (p n : ℕ) :
    layer G (p^n) ≃ layer (primaryComponent G p) (p^n) where
  toFun x := ⟨⟨x.val,⟨n,x.property⟩⟩,Subtype.ext x.property⟩
  invFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext (Subtype.ext rfl)

/-- The exact finite layer cardinal preserves both split factors. -/
theorem split_layer_cardinality (p n : ℕ) (r : G →+ persistentPrimary G p)
    (hr : ∀ x : persistentPrimary G p, r x.val=x) :
    Nat.card (layer G (p^n)) =
      Nat.card (layer (persistentPrimary G p) (p^n)) *
        Nat.card (layer (primaryComponent G p ⊓ r.ker : AddSubgroup G) (p^n)) := by
  rw [Nat.card_congr (layerPrimaryEquiv G p n),
      Nat.card_congr (layerEquivOfAddEquiv (primarySplitEquiv G p r hr) (p^n)),
      Nat.card_congr (layerProdEquiv (p^n)), Nat.card_prod]

/-- Beyond stabilization, the complement contributes its full exact finite
cardinality, while the persistent component contributes p^(d*n).
No estimate or unproved finiteness of Sha is used. -/
theorem stabilized_split_cardinality (p K d n : ℕ) (hp : p.Prime)
    (hf : Finite (layer G p)) (hs : ∀k≥K, imageRank G p k=d) (hn : K≤n)
    (r : G →+ persistentPrimary G p) (hr : ∀ x : persistentPrimary G p, r x.val=x) :
    Nat.card (layer G (p^n)) =
      p^(d*n) * Nat.card (primaryComponent G p ⊓ r.ker : AddSubgroup G) := by
  rw [split_layer_cardinality G p n r hr,persistent_layer_card G p K d n hp hf hs]
  let C := (primaryComponent G p ⊓ r.ker : AddSubgroup G)
  change p^(d*n)*Nat.card (layer C (p^n))=p^(d*n)*Nat.card C
  have hkill (x : C) : p^n • x=0 := by
    have hh : p^K • x.val=0 :=
      reduced_complement_bounded G p K d hp hf hs r hr x.property.1 x.property.2
    apply Subtype.ext
    have hdiv := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mpr hn
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hh).trans hdiv)
  let e : layer C (p^n) ≃ C :=
    ⟨Subtype.val,fun x => ⟨x,hkill x⟩,fun _ => Subtype.ext rfl,fun _ => rfl⟩
  rw [Nat.card_congr e]

/-- The exact native arithmetic residual is a finite coefficient times
p^(d*n), for every n beyond an attained rank-stabilization index. Both
the complement and persistent factor are actual subgroup objects. -/
theorem sha_primary_exact_residual (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    ∃ K d : ℕ, ∃ r : sha E →+ persistentPrimary (sha E) p,
      (∀ x : persistentPrimary (sha E) p, r x.val=x) ∧
      Finite (primaryComponent (sha E) p ⊓ r.ker : AddSubgroup (sha E)) ∧
      (∀ n ≥ K, Nat.card (layer (sha E) (p^n)) =
        p^(d*n) * Nat.card (primaryComponent (sha E) p ⊓ r.ker : AddSubgroup (sha E))) ∧
      (0 < d ↔ ∃ a : ℕ → sha E, a 0 ≠ 0 ∧ (∀ k,p • a (k+1)=a k) ∧
        ∀ k, addOrderOf (a k)=p^(k+1)) := by
  have hf := finite_sha_layer E p hp.pos
  obtain ⟨K,d,hs⟩ := sha_primary_rank_stabilizes E p hp
  obtain ⟨r,hr,hfin,_⟩ := sha_primary_split E p hp
  exact ⟨K,d,r,hr,hfin,fun n hn => stabilized_split_cardinality (sha E) p K d n hp hf hs hn r hr,
    positive_stable_rank_iff_exact_tower (sha E) p K d hp hf hs⟩

#print axioms sha_primary_exact_residual
#print axioms layerEquivOfAddEquiv
#print axioms layerProdEquiv
#print axioms layerPrimaryEquiv
#print axioms split_layer_cardinality
#print axioms stabilized_split_cardinality
#print axioms persistentFirstLayerEquiv
#print axioms persistent_first_card
#print axioms persistent_successive_surjective
#print axioms persistent_layer_card
#print axioms sha_persistent_exact_growth
end ATK.LEGIShaPersistentCardinality

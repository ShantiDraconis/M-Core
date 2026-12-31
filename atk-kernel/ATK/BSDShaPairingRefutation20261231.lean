import ATK.BSDShaPairingRadical20261231

open Classical
namespace ATK.BSDShaPairingRefutation
open ATK.FiniteTorsionLayers ATK.BSDShaPersistentPrimary

/-- Genuine rational quotient ℚ/ℤ, not a replacement model of elliptic Sha. -/
abbrev RCircle := AddCircle (1 : ℚ)

local instance : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩

theorem rational_circle_torsion (x : RCircle) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨q,rfl⟩ := QuotientAddGroup.mk_surjective x
  have ho : addOrderOf ((q : ℚ) : RCircle) = q.den := by
    simpa using (AddCircle.addOrderOf_coe_rat (p := (1:ℚ)) (q := q))
  exact ⟨q.den,q.pos,by rw [←ho]; exact addOrderOf_nsmul_eq_zero _⟩

theorem rational_circle_divisible (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun x : RCircle => n • x) := by
  intro x
  obtain ⟨q,rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨((q / n : ℚ) : RCircle),?_⟩
  change n • ((q / n : ℚ) : RCircle) = (q : RCircle)
  rw [←AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul, mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hn.ne')]

theorem rational_circle_finite_layers (n : ℕ) (hn : 0<n) :
    Finite (layer RCircle n) := by
  exact (AddCircle.finite_torsion (1:ℚ) hn).to_subtype

/-- Exact cardinal n for the nth layer, not simply finiteness. -/
theorem rational_circle_layer_cardinality (n : ℕ) (hn : 0<n) :
    Nat.card (layer RCircle n) = n := by
  letI := rational_circle_finite_layers n hn
  apply le_antisymm
  · let f : Fin n → layer RCircle n := fun m =>
      ⟨((m.val / n * (1:ℚ) : ℚ) : RCircle), (AddCircle.nsmul_eq_zero_iff hn).2 ⟨m.val,m.isLt,rfl⟩⟩
    have hs : Function.Surjective f := by
      intro x
      obtain ⟨m,hm,hx⟩ := (AddCircle.nsmul_eq_zero_iff hn).1 x.property
      exact ⟨⟨m,hm⟩,Subtype.ext hx⟩
    simpa using Nat.card_le_card_of_surjective _ hs
  · let a : RCircle := (((1:ℚ)/n : ℚ) : RCircle)
    have ha : addOrderOf a = n := AddCircle.addOrderOf_period_div hn
    have hk : n • a = 0 := by rw [←ha]; exact addOrderOf_nsmul_eq_zero _
    let f : AddSubgroup.zmultiples a → layer RCircle n := fun x =>
      ⟨x.val,by
        obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
        change n • x.val = 0
        rw [←hm, smul_comm n m a, hk, smul_zero]⟩
    have hi : Function.Injective f := fun x y h => Subtype.ext (congrArg (fun z : layer RCircle n => z.val) h)
    have hh := Nat.card_le_card_of_injective f hi
    rwa [Nat.card_zmultiples,ha] at hh

theorem rational_circle_not_finite : ¬ Finite RCircle := by
  intro h
  letI := h
  let n := Nat.card RCircle+1
  have hh := Nat.card_le_card_of_injective (fun x : layer RCircle n => x.val) Subtype.val_injective
  rw [rational_circle_layer_cardinality n (Nat.succ_pos _)] at hh
  omega

/-- Every bilinear pairing on this concrete divisible torsion group is
zero, whatever its abelian codomain: this is why the full nondegeneracy
hypothesis cannot be inferred from finiteness of all layers. -/
theorem rational_circle_all_pairings_zero {A : Type*} [AddCommGroup A]
    (b : RCircle →+ (RCircle →+ A)) (x y : RCircle) : b x y = 0 := by
  obtain ⟨n,hn,hy⟩ := rational_circle_torsion y
  obtain ⟨z,hz⟩ := rational_circle_divisible n hn x
  change n • z = x at hz
  calc
    b x y = b (n • z) y := by rw [hz]
    _ = n • b z y := by rw [map_nsmul]; rfl
    _ = b z (n • y) := (map_nsmul (b z) n y).symm
    _ = 0 := by rw [hy,map_zero]

/-- Refutes the route from finite all-n layers (even with exact cardinal
known) and torsion to global finiteness. It does not refute BSD. -/
theorem finite_layer_torsion_not_sufficient :
    (∀ x : RCircle, ∃ n : ℕ, 0 < n ∧ n • x = 0) ∧
    (∀ n : ℕ, 0<n → Finite (layer RCircle n)) ∧
    (∀ n : ℕ, 0<n → Nat.card (layer RCircle n)=n) ∧
    ¬ Finite RCircle :=
  ⟨rational_circle_torsion,rational_circle_finite_layers,
   rational_circle_layer_cardinality,rational_circle_not_finite⟩

#print axioms rational_circle_torsion
#print axioms rational_circle_divisible
#print axioms rational_circle_finite_layers
#print axioms rational_circle_layer_cardinality
#print axioms rational_circle_not_finite
#print axioms rational_circle_all_pairings_zero
#print axioms finite_layer_torsion_not_sufficient
end ATK.BSDShaPairingRefutation

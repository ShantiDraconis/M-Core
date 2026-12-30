import ATK.FiniteTorsionLayers
namespace ATK.FiniteTorsionCardBounds
open ATK.FiniteTorsionLayers
variable (G : Type*) [AddCommGroup G]

/-- Exact cardinal bound, from the finite kernel/range of multiplication by b. -/
theorem card_layer_mul_le (a b : ℕ) (ha : Finite (layer G a))
    (hb : Finite (layer G b)) :
    Nat.card (layer G (a*b)) ≤ Nat.card (layer G a) * Nat.card (layer G b) := by
  letI : Finite (layer G a) := ha
  letI : Finite (layer G b) := hb
  let f : layer G (a*b) →+ layer G a :=
    { toFun := fun x => ⟨b • x.val, by
        change a • (b • x.val) = 0
        rw [← mul_nsmul, Nat.mul_comm b a]
        exact x.property⟩
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp }
  let g : f.ker → layer G b := fun x => ⟨x.val.val, by
      have hx : f x.val = 0 := x.property
      exact congrArg (fun z : layer G a => z.val) hx⟩
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : layer G b => z.val) h
  have hk := Nat.card_le_card_of_injective g hg
  have hr := Nat.card_le_card_of_injective (fun x : f.range => x.val) Subtype.val_injective
  rw [← AddSubgroup.card_ker_mul_card_range f, Nat.mul_comm (Nat.card (layer G a))]
  exact Nat.mul_le_mul hk hr

theorem card_prime_power_layers (p : ℕ) (hp : p.Prime)
    (hfinite : Finite (layer G p)) (k : ℕ) :
    Nat.card (layer G (p^k)) ≤ (Nat.card (layer G p))^k := by
  have hfinite_pow (n : ℕ) : Finite (layer G (p^n)) := by
    induction n with
    | zero =>
      letI : Subsingleton (layer G (p^0)) := ⟨fun a b => by
        apply Subtype.ext
        have ha : p^0 • a.val = 0 := a.property
        have hb : p^0 • b.val = 0 := b.property
        simpa only [pow_zero,one_nsmul] using ha.trans hb.symm⟩
      infer_instance
    | succ n ih => rw [pow_succ]; exact finite_layer_mul G (p^n) p ih hfinite
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    haveI : Subsingleton (layer G 1) := ⟨fun a b => by
      apply Subtype.ext
      have ha : 1 • a.val = 0 := a.property
      have hb : 1 • b.val = 0 := b.property
      simpa only [one_nsmul] using ha.trans hb.symm⟩
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (card_layer_mul_le G (p^k) p (hfinite_pow k) hfinite).trans (Nat.mul_le_mul_right _ ih)

#print axioms card_layer_mul_le
#print axioms card_prime_power_layers
end ATK.FiniteTorsionCardBounds

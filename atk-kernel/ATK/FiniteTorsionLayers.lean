import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Int.GCD

/-! A finite-exponent reduction which separates the exponent, the prime
layers and finite support, without treating torsion as finiteness. -/
namespace ATK.FiniteTorsionLayers

variable (G : Type*) [AddCommGroup G]

def layer (n : ℕ) : AddSubgroup G := (nsmulAddMonoidHom n : G →+ G).ker

theorem finite_layer_mul (a b : ℕ) (ha : Finite (layer G a))
    (hb : Finite (layer G b)) : Finite (layer G (a*b)) := by
  letI : Finite (layer G a) := ha
  letI : Finite (layer G b) := hb
  let f : layer G (a*b) →+ layer G a :=
    { toFun := fun x => ⟨b • x.val, by
        change a • (b • x.val) = 0
        rw [← mul_nsmul, Nat.mul_comm b a]
        exact x.property⟩
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp [nsmul_add] }
  apply f.finite_iff_finite_ker_range.mpr
  constructor
  · let g : f.ker → layer G b := fun x => ⟨x.val.val, by
      have hx : f x.val = 0 := x.property
      exact congrArg (fun z : layer G a => z.val) hx⟩
    exact Finite.of_injective g (by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : layer G b => z.val) h)
  · infer_instance

theorem finite_positive_layer_of_prime_layers
    (h : ∀ p : ℕ, p.Prime → Finite (layer G p)) (n : ℕ) :
    0 < n → Finite (layer G n) := by
  induction n using Nat.recOnMul with
  | zero => intro hn; exact (Nat.not_lt_zero _ hn).elim
  | one =>
    intro _
    letI : Subsingleton (layer G 1) := ⟨fun a b => by
      apply Subtype.ext
      have ha : 1 • a.val = 0 := a.property
      have hb : 1 • b.val = 0 := b.property
      simpa only [one_nsmul] using ha.trans hb.symm
    ⟩
    infer_instance
  | prime p hp => intro _; exact h p hp
  | mul a b ha hb =>
    intro hn
    have hpa : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    have hpb : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    exact finite_layer_mul G a b (ha hpa) (hb hpb)

theorem finite_iff_uniform_exponent_prime_layers :
    Finite G ↔ (∃ n : ℕ, 0 < n ∧ ∀ a : G, n • a = 0) ∧
      (∀ p : ℕ, p.Prime → Finite (layer G p)) := by
  constructor
  · intro h
    letI : Finite G := h
    exact ⟨⟨Nat.card G, Nat.card_pos, fun _ => card_nsmul_eq_zero'⟩,
      fun p _ => inferInstance⟩
  · rintro ⟨⟨n,hn,he⟩,hp⟩
    letI : Finite (layer G n) := finite_positive_layer_of_prime_layers G hp n hn
    exact Finite.of_injective (fun x : G => (⟨x,he x⟩ : layer G n))
      (fun x y hxy => congrArg (fun a : layer G n => a.val) hxy)

theorem primary_support_of_uniform_exponent {n p k : ℕ} (hcop : n.Coprime p)
    (he : ∀ a : G, n • a = 0) (x : G) (hx : p^k • x = 0) :
    x = 0 := by
  have hg : n.gcd (p^k) • x = 0 := gcd_nsmul_eq_zero.mpr ⟨he x,hx⟩
  rw [(hcop.pow_right k).gcd_eq_one, one_nsmul] at hg
  exact hg

#print axioms finite_layer_mul
#print axioms finite_positive_layer_of_prime_layers
#print axioms finite_iff_uniform_exponent_prime_layers
#print axioms primary_support_of_uniform_exponent
end ATK.FiniteTorsionLayers

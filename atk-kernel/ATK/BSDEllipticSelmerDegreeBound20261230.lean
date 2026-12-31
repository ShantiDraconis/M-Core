import ATK.BSDEllipticSelmerAffineRepresentation20261230
import Mathlib.GroupTheory.Index
open Field Classical
namespace ATK.BSDEllipticSelmerDegreeBound
open ATK.BSDRefinada ATK.BSDEllipticSelmerAffineRepresentation

/-- Concrete numerical bound for the index of the kernel of the affine
Galois homomorphism. The finite-coefficient hypothesis is explicit. -/
theorem affine_kernel_index_bound (E : WeierstrassCurve ℚ) (n : ℕ)
    [Finite (TorsionPoint E n)] (g : cociclos E)
    (hg : ∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) :
    (affineRepresentation E n g hg).ker.index ≤
      (Nat.card (TorsionPoint E n)) ^ (Nat.card (TorsionPoint E n) + 1) := by
  let T := Multiplicative (TorsionPoint E n)
  let A := MulAut T
  have hT : Finite T := inferInstance
  letI : Finite T := hT
  letI : Finite A := Finite.of_injective (fun f : A => (f : T → T))
    (fun f h hfh => DFunLike.coe_injective hfh)
  let S := T ⋊[MonoidHom.id A] A
  letI : Finite S := Finite.of_equiv (T × A) SemidirectProduct.equivProd.symm
  have hb : Nat.card A ≤ Nat.card (T → T) :=
    Nat.card_le_card_of_injective (fun f : A => (f : T → T))
      (fun f h hfh => DFunLike.coe_injective hfh)
  rw [Subgroup.index_ker]
  calc
    _ ≤ Nat.card S := Nat.card_le_card_of_injective
      (fun x : (affineRepresentation E n g hg).range => (x.val : S)) Subtype.val_injective
    _ = Nat.card T * Nat.card A := SemidirectProduct.card
    _ ≤ Nat.card T * Nat.card (T → T) := Nat.mul_le_mul_left _ hb
    _ = Nat.card T ^ (Nat.card T + 1) := by rw [Nat.card_fun,pow_succ,Nat.mul_comm]

#print axioms affine_kernel_index_bound
end ATK.BSDEllipticSelmerDegreeBound

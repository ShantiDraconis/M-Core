import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import ATK.BSDEllipticSelmerUnramified20261230

open Classical Algebra NumberField
namespace ATK.BSDInertiaUnramified

/-- The precise arithmetic IsUnramifiedIn consumer follows if the actual
inertia subgroup of each prime is trivial. Residue separability is supplied
by the finite residue field of the rational prime. -/
theorem unramified_of_inertia_trivial (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) (hp : p.Prime)
    (hI : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], P.LiesOver (Ideal.span {(p:ℤ)}) →
       P.inertia (L ≃ₐ[ℚ] L) = ⊥) :
    Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p:ℤ)}) := by
  let q : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hq : q.IsPrime := by
    exact (Ideal.isPrime_int_iff).mpr (by exact Or.inr ⟨p,hp,rfl⟩)
  letI := hq
  apply (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one).mpr
  intro P hP hlo
  letI := hP
  letI : P.LiesOver q := hlo
  have h := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) q P
  rw [hI P hlo] at h
  have he : Nat.card (⊥ : Subgroup (L ≃ₐ[ℚ] L)) = 1 :=
    Nat.card_unique
  rw [he, Ideal.ramificationIdxIn_eq_ramificationIdx q P (L ≃ₐ[ℚ] L)] at h
  exact h.symm

open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient ATK.BSDEllipticSelmerHermite
open ATK.BSDEllipticSelmerUnramified

/-- The exact Selmer consumer now depends only on a common finite support
for the actual inertia subgroups of its affine number fields. -/
theorem finite_selmer_of_trivial_affine_inertia
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hI : ∀ (z : selmerZ E n) (p : ℕ), p.Prime → p∉S →
      ∀ (P : Ideal (𝓞 (selmerField E n hn z))) [P.IsPrime],
        P.LiesOver (Ideal.span {(p:ℤ)}) →
        P.inertia ((selmerField E n hn z) ≃ₐ[ℚ] (selmerField E n hn z)) = ⊥) :
    Finite (EllipticSelmer E n) := by
  apply finite_selmer_of_common_unramified E n hn S hS
  intro z p hp hpS
  let L := selmerField E n hn z
  letI : FiniteDimensional ℚ L := selmerField_finite E n hn z
  letI : NumberField L := @NumberField.mk _ _ inferInstance (selmerField_finite E n hn z)
  letI : IsGalois ℚ L := ATK.BSDEllipticAffineField.affineField_galois E n hn z.val
    (ATK.BSDEllipticSelmerHermite.selmerZ_torsion E n z)
  apply unramified_of_inertia_trivial L p hp
  intro P hP hlo
  exact hI z p hp hpS P hlo

#print axioms unramified_of_inertia_trivial
#print axioms finite_selmer_of_trivial_affine_inertia
end ATK.BSDInertiaUnramified

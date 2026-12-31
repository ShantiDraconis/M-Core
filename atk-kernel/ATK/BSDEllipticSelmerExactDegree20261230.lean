
import ATK.BSDEllipticSelmerUnramified20261230
import ATK.BSDEllipticDegreeParallelogram20261230

open Field Classical NumberField
namespace ATK.BSDEllipticSelmerExactDegree
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient
open ATK.BSDEllipticSelmerAffineRepresentation ATK.BSDEllipticUniversalKummer
open ATK.BSDEllipticAffineField ATK.BSDEllipticSelmerHermite
open ATK.BSDTraceDualBound ATK.BSDEllipticDegreeParallelogram

theorem pontosBar_torsion_card_square (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) : Nat.card (TorsionPoint E n)=n^2 := by
  letI : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  exact card_all_torsion_square (E.baseChange (AlgebraicClosure ℚ)) n hn.ne'

theorem native_selmerField_degree_bound_square (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) (z : selmerZ E n) :
    Module.finrank ℚ (selmerField E n hn z) ≤ (n^2)^(n^2+1) := by
  have h := affineField_degree_bound E n hn z.val (selmerZ_torsion E n z)
  rw [pontosBar_torsion_card_square E n hn] at h
  exact h

theorem native_discriminant_bound_square_of_unramified
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n)
    (z : selmerZ E n) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hU : ∀ p : ℕ, p.Prime → p∉S →
      Algebra.IsUnramifiedIn (𝓞 (selmerField E n hn z)) (Ideal.span {(p:ℤ)})) :
    (selmerDiscriminant E n hn z).natAbs ≤
      (∏ p ∈ S, p)^(((n^2)^(n^2+1))*((n^2)^(n^2+1))*(((n^2)^(n^2+1))+1)) := by
  let L := selmerField E n hn z
  letI : FiniteDimensional ℚ L := selmerField_finite E n hn z
  letI : NumberField L := @NumberField.mk _ _ inferInstance (selmerField_finite E n hn z)
  letI : IsGalois ℚ L := affineField_galois E n hn z.val (selmerZ_torsion E n z)
  exact discriminant_bound_of_unramified L S hS hU ((n^2)^(n^2+1))
    (native_selmerField_degree_bound_square E n hn z)

#print axioms pontosBar_torsion_card_square
#print axioms native_selmerField_degree_bound_square
#print axioms native_discriminant_bound_square_of_unramified
end ATK.BSDEllipticSelmerExactDegree


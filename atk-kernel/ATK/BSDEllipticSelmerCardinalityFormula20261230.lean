import ATK.BSDEllipticSelmerCardinality20261230
import ATK.BSDShaLCMExhaustion20261230
open Field Classical WeierstrassCurve
namespace ATK.BSDEllipticSelmerCardinalityFormula
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient
open ATK.BSDEllipticUniversalKummer ATK.BSDEllipticSelmerCardinality
open ATK.BSDMordellWeilQuotientCardinality ATK.FiniteTorsionLayers ATK.BSDShaLCMExhaustion
open ATK.LigacaoBSD ATK.BSDEllipticKummerExact

theorem rational_torsion_layer_finite (E : WeierstrassCurve ℚ) [E.IsElliptic] {n : ℕ}
    (hn : 0<n) : Finite (layer (RationalPoint E) n) := by
  letI := pontosBar_n_torsion_finite E n hn
  let f : layer (RationalPoint E) n → ATK.BSDEllipticSelmerAffineRepresentation.TorsionPoint E n :=
    fun x => ⟨rationalInclusion E x.val,by
      change n • rationalInclusion E x.val = 0
      rw [←map_nsmul,show n • x.val=0 from x.property,map_zero]⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply Affine.Point.map_injective (W' := E) (Algebra.ofId ℚ (AlgebraicClosure ℚ))
  exact congrArg (fun z : ATK.BSDEllipticSelmerAffineRepresentation.TorsionPoint E n => z.val) h

/-- Once arithmetic Selmer finiteness is supplied, the exact classical integer
cardinality quotient follows from Kummer and the certified Mordell-Weil theorem. -/
theorem sha_layer_cardinality_formula (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) [Finite (EllipticSelmer E n)] :
    Nat.card (layer (sha E) n) =
      Nat.card (EllipticSelmer E n) /
        (n ^ (postoMW E).toNat * Nat.card (layer E.toAffine.Point n)) := by
  have h := selmer_cardinality_product E n hn
  change Nat.card (EllipticSelmer E n) =
      Nat.card (E.toAffine.Point ⧸ (nsmulAddMonoidHom (α:=E.toAffine.Point) n).range) *
      Nat.card (layer (sha E) n) at h
  rw [mw_quotient_cardinality E hn] at h
  letI : Finite (layer E.toAffine.Point n) := rational_torsion_layer_finite E hn
  have hp : 0 < n ^ (postoMW E).toNat * Nat.card (layer E.toAffine.Point n) :=
    Nat.mul_pos (pow_pos hn _) Nat.card_pos
  rw [h,Nat.mul_div_cancel_left _ hp]

/-- The exact lcm-exhaustion parameter B_k is the Selmer/Mordell–Weil quotient,
with no uniform boundedness assumption. -/
theorem sha_B_lcm_formula (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (k : ℕ) [Finite (EllipticSelmer E (scale k))] :
    B (sha E) k =
      Nat.card (EllipticSelmer E (scale k)) /
        (scale k ^ (postoMW E).toNat * Nat.card (layer E.toAffine.Point (scale k))) :=
  sha_layer_cardinality_formula E (scale k) (scale_pos k)

#print axioms rational_torsion_layer_finite
#print axioms sha_layer_cardinality_formula
#print axioms sha_B_lcm_formula
end ATK.BSDEllipticSelmerCardinalityFormula

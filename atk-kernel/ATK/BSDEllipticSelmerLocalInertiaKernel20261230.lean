import ATK.BSDEllipticInertiaFixed20261230
import ATK.BSDEllipticLocalValuationModel20261230
import ATK.BSDEllipticLocalKummer20261230
import ATK.BSDEllipticSelmerHermite20261230

open Classical Field NumberField WeierstrassCurve WeierstrassCurve.Affine
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient
open ATK.BSDEllipticSelmerAffineRepresentation ATK.BSDEllipticSelmerHermite
open ATK.BSDEllipticAffineField ATK.BSDEllipticInertiaFixed
open ATK.BSDEllipticValuationComplement ATK.BSDEllipticLocalKummer
open ATK.BSDEllipticLocalValuationModel
namespace ATK.BSDEllipticSelmerLocalInertiaKernel

/-- The genuine affine Galois representation of the Selmer cocycle
is trivial on the restriction of a local automorphism with inertia
conditions. Both the translation and the linear torsion action are killed. -/
theorem affine_rep_res_inertia_one
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n)
    (z : selmerZ E n) (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (p.adicCompletion ℚ))
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (AlgebraicClosure (p.adicCompletion ℚ)) Γ)
    (hW : IntegralCoefficients v (E.baseChange (AlgebraicClosure (p.adicCompletion ℚ))))
    (hD : v (E.baseChange (AlgebraicClosure (p.adicCompletion ℚ))).Δ = 1)
    (hu : IsUnit (n : v.valuationSubring))
    (σ : absoluteGaloisGroup (p.adicCompletion ℚ))
    (hval : ∀ x, v (gal σ x)=v x)
    (hres : ∀ x, v x ≤ 1 → v (gal σ x-x) < 1) :
    affineRepresentation E n z.val (selmerZ_torsion E n z) (res ι σ) = 1 := by
  let K := p.adicCompletion ℚ
  let F := AlgebraicClosure K
  let aF : Algebra ℚ F := inferInstance
  let σQ : F ≃ₐ[ℚ] F := (gal σ).restrictScalars ℚ
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  letI : Algebra ℚ F := aF
  have fixed (P : PontosBar E K) (hP : n • acao E σ P=n • P) : acao E σ P=P :=
    point_fixed_of_inertia_nsmul_fixed v E hW hD σQ hval hres n (Nat.ne_of_gt hn) hu P hP
  obtain ⟨P,m,hm,hc⟩ := selmer_adic_kummer_point E n z p ι
  have hmt : n • (acao E σ m-m)=0 := by
    rw [←hc σ,←map_nsmul,selmerZ_torsion E n z,map_zero]
  have hmf := fixed m (sub_eq_zero.mp (by rwa [nsmul_sub] at hmt))
  have hz : (z.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) (res ι σ)=0 := by
    apply (Point.map_injective (W' := E.toAffine) ι)
    rw [hc σ,hmf,sub_self,map_zero]
  have htor (T : TorsionPoint E n) : acao E (res ι σ) T.val = T.val := by
    apply (Point.map_injective (W' := E.toAffine) ι)
    rw [map_acao]
    apply fixed
    rw [←map_nsmul,←map_nsmul,show n • T.val = 0 from T.property,map_zero,map_zero]
  apply SemidirectProduct.ext
  · apply Subtype.ext
    exact hz
  · ext T
    exact htor T

/-- The local restriction lies in the fixing subgroup of the actual
affine number field. The global arithmetic lift is the remaining step. -/
theorem res_mem_affine_fixingSubgroup
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n)
    (z : selmerZ E n) (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (p.adicCompletion ℚ))
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (AlgebraicClosure (p.adicCompletion ℚ)) Γ)
    (hW : IntegralCoefficients v (E.baseChange (AlgebraicClosure (p.adicCompletion ℚ))))
    (hD : v (E.baseChange (AlgebraicClosure (p.adicCompletion ℚ))).Δ = 1)
    (hu : IsUnit (n : v.valuationSubring))
    (σ : absoluteGaloisGroup (p.adicCompletion ℚ))
    (hval : ∀ x, v (gal σ x)=v x)
    (hres : ∀ x, v x ≤ 1 → v (gal σ x-x) < 1) :
    res ι σ ∈ (selmerField E n hn z).fixingSubgroup := by
  rw [selmerField,affineField_fixingSubgroup]
  exact affine_rep_res_inertia_one E n hn z p ι v hW hD hu σ hval hres

/-- At every good place an actual local valuation model is available;
for that model all residue-trivial, valuation-preserving local automorphisms
restrict to the fixing subgroup of the affine field. No chart, multiplier
unit or good reduction data is assumed externally. -/
theorem good_place_local_inertia_kernel
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n)
    (z : selmerZ E n) (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hp : p ∉ ATK.BSDEllipticFiniteBadPlaces.badPlaces E n) :
    ∃ (V : ValuationSubring (AlgebraicClosure (p.adicCompletion ℚ)))
      (g : p.adicCompletionIntegers ℚ →+* V),
      IsLocalHom g ∧
      V.subtype.comp g =
        (algebraMap (p.adicCompletion ℚ) (AlgebraicClosure (p.adicCompletion ℚ))).comp
          (algebraMap (p.adicCompletionIntegers ℚ) (p.adicCompletion ℚ)) ∧
      ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (p.adicCompletion ℚ))
        (σ : absoluteGaloisGroup (p.adicCompletion ℚ)),
        (∀ x, V.valuation (gal σ x)=V.valuation x) →
        (∀ x, V.valuation x ≤ 1 → V.valuation (gal σ x-x) < 1) →
        res ι σ ∈ (selmerField E n hn z).fixingSubgroup := by
  obtain ⟨V,g,W0,hlocal,hg,hmodel,hD,hu⟩ :=
    exists_local_valuation_model E n (Nat.ne_of_gt hn) p hp
  refine ⟨V,g,hlocal,hg,?_⟩
  intro ι σ hv hr
  have hW : IntegralCoefficients V.valuation (E.baseChange (AlgebraicClosure (p.adicCompletion ℚ))) := by
    rw [←hmodel]
    exact ⟨V.valuation_le_one W0.a₁,V.valuation_le_one W0.a₂,V.valuation_le_one W0.a₃,
      V.valuation_le_one W0.a₄,V.valuation_le_one W0.a₆⟩
  have hd : V.valuation (E.baseChange (AlgebraicClosure (p.adicCompletion ℚ))).Δ=1 := by
    rw [←hmodel,map_Δ]
    exact (V.valuation_eq_one_iff W0.Δ).mp hD
  have hvV : V.valuation.valuationSubring=V := by
    ext a
    simp
  have hun : IsUnit (n : V.valuation.valuationSubring) := by
    rw [hvV]
    exact hu
  exact res_mem_affine_fixingSubgroup E n hn z p ι V.valuation hW hd hun σ hv hr

#print axioms good_place_local_inertia_kernel
#print axioms affine_rep_res_inertia_one
#print axioms res_mem_affine_fixingSubgroup
end ATK.BSDEllipticSelmerLocalInertiaKernel

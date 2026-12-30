
import ATK.BSDEllipticUniversalKummer20261230
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

open Field Classical Filter Topology
namespace ATK.BSDEllipticAffineField
open ATK.BSDRefinada ATK.BSDEllipticCoboundaryContinuity
open ATK.BSDEllipticSelmerAffineRepresentation ATK.BSDEllipticUniversalKummer

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n)
variable (g : cociclos E)
variable (hg : ∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ=0)
include hn

theorem affine_locally_constant :
    IsLocallyConstant (affineRepresentation E n g hg) := by
  letI : Finite (TorsionPoint E n) := pontosBar_n_torsion_finite E n hn
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have horb : ∀ᶠ τ in 𝓝 σ, ∀ T : TorsionPoint E n, acao E τ T.val=acao E σ T.val :=
    Filter.eventually_all.mpr (fun T => (point_orbit_locallyConstant E T.val).eventually_eq σ)
  filter_upwards [g.property.1.eventually_eq σ,horb] with τ ht hT
  apply SemidirectProduct.ext
  · apply Subtype.ext
    exact ht
  · ext T
    exact hT T

theorem affine_ker_open :
    IsOpen ((affineRepresentation E n g hg).ker : Set (absoluteGaloisGroup ℚ)) :=
  (affine_locally_constant E n hn g hg).isOpen_fiber 1

noncomputable def affineClosedKernel : ClosedSubgroup (absoluteGaloisGroup ℚ) where
  toSubgroup := (affineRepresentation E n g hg).ker
  isClosed' := (affine_locally_constant E n hn g hg).isClosed_fiber 1

noncomputable def affineField : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.fixedField (affineClosedKernel E n hn g hg).toSubgroup

theorem affineField_fixingSubgroup :
    (affineField E n hn g hg).fixingSubgroup = (affineRepresentation E n g hg).ker :=
  InfiniteGalois.fixingSubgroup_fixedField (affineClosedKernel E n hn g hg)

theorem affineField_finite : FiniteDimensional ℚ (affineField E n hn g hg) := by
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  rw [affineField_fixingSubgroup]
  exact affine_ker_open E n hn g hg

theorem affineField_galois : IsGalois ℚ (affineField E n hn g hg) := by
  apply (InfiniteGalois.normal_iff_isGalois _).mp
  rw [affineField_fixingSubgroup]
  exact MonoidHom.normal_ker (affineRepresentation E n g hg)

theorem affineField_degree :
    Module.finrank ℚ (affineField E n hn g hg) = (affineRepresentation E n g hg).ker.index := by
  letI := affineField_finite E n hn g hg
  letI := affineField_galois E n hn g hg
  let L := affineField E n hn g hg
  letI : IsGalois ℚ L := affineField_galois E n hn g hg
  have hker : (affineRepresentation E n g hg).ker = (AlgEquiv.restrictNormalHom L).ker := by
    rw [L.restrictNormalHom_ker]
    exact (affineField_fixingSubgroup E n hn g hg).symm
  let e := QuotientGroup.liftEquiv (affineRepresentation E n g hg).ker
    (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ)) hker
  rw [← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr e.toEquiv).symm

theorem affineField_degree_bound :
    Module.finrank ℚ (affineField E n hn g hg) ≤
      (Nat.card (TorsionPoint E n)) ^ (Nat.card (TorsionPoint E n)+1) := by
  rw [affineField_degree E n hn g hg]
  exact native_affine_kernel_index_bound E n hn g hg

#print axioms affine_locally_constant
#print axioms affine_ker_open
#print axioms affineField_fixingSubgroup
#print axioms affineField_finite
#print axioms affineField_galois
#print axioms affineField_degree
#print axioms affineField_degree_bound
end ATK.BSDEllipticAffineField


import ATK.BSDEllipticKummerGeometry20261230
import ATK.FiniteTorsionLayers
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Data.Fintype.Perm
open Field Classical
namespace ATK.BSDEllipticSelmerAffineRepresentation
open ATK.BSDRefinada ATK.BSDEllipticCoboundaryContinuity
open ATK.FiniteTorsionLayers

noncomputable abbrev TorsionPoint (E : WeierstrassCurve ℚ) (n : ℕ) := layer (PontosBar E ℚ) n

theorem action_one (E : WeierstrassCurve ℚ) (P : PontosBar E ℚ) :
    acao E (1 : absoluteGaloisGroup ℚ) P = P := by
  cases P <;> rfl

/-- Genuine action on the geometric n-torsion subgroup. -/
noncomputable def torsionAction (E : WeierstrassCurve ℚ) (n : ℕ)
    (σ : absoluteGaloisGroup ℚ) : TorsionPoint E n ≃+ TorsionPoint E n where
  toFun T := ⟨acao E σ T.val, by
    change n • acao E σ T.val = 0
    rw [←map_nsmul,show n • T.val = 0 from T.property,map_zero]⟩
  invFun T := ⟨acao E σ⁻¹ T.val, by
    change n • acao E σ⁻¹ T.val = 0
    rw [←map_nsmul,show n • T.val = 0 from T.property,map_zero]⟩
  left_inv T := by
    apply Subtype.ext
    change acao E σ⁻¹ (acao E σ T.val) = T.val
    rw [←action_mul,inv_mul_cancel,action_one]
  right_inv T := by
    apply Subtype.ext
    change acao E σ (acao E σ⁻¹ T.val) = T.val
    rw [←action_mul,mul_inv_cancel,action_one]
  map_add' T U := by
    apply Subtype.ext
    exact map_add (acao E σ) T.val U.val

/-- The linear action is an actual homomorphism to the automorphism group. -/
noncomputable def torsionAutRepresentation (E : WeierstrassCurve ℚ) (n : ℕ) :
    absoluteGaloisGroup ℚ →* MulAut (Multiplicative (TorsionPoint E n)) where
  toFun σ := (torsionAction E n σ).toMultiplicative
  map_one' := by
    ext T
    exact action_one E T.val
  map_mul' σ τ := by
    ext T
    exact action_mul E σ τ T.val

/-- Every actual n-torsion valued cocycle yields its affine (semidirect)
Galois homomorphism, without assuming finite Sha. -/
noncomputable def affineRepresentation (E : WeierstrassCurve ℚ) (n : ℕ)
    (g : cociclos E)
    (hg : ∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) :
    absoluteGaloisGroup ℚ →*
      (Multiplicative (TorsionPoint E n) ⋊[MonoidHom.id _]
        MulAut (Multiplicative (TorsionPoint E n))) where
  toFun σ := ⟨Multiplicative.ofAdd ⟨(g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ,hg σ⟩,
      torsionAutRepresentation E n σ⟩
  map_one' := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      change (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) 1 = 0
      have h := g.property.2 1 1
      rw [one_mul,action_one] at h
      exact (add_eq_left.mp h.symm)
    · exact map_one (torsionAutRepresentation E n)
  map_mul' σ τ := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      exact g.property.2 σ τ
    · exact map_mul (torsionAutRepresentation E n) σ τ

#print axioms action_one
#print axioms torsionAction
#print axioms torsionAutRepresentation
#print axioms affineRepresentation
end ATK.BSDEllipticSelmerAffineRepresentation

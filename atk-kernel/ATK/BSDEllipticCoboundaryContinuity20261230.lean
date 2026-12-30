import ATK.BSDEllipticKummerLift20261230
import Mathlib.FieldTheory.KrullTopology

open Field Classical Filter Topology
namespace ATK.BSDEllipticCoboundaryContinuity
open ATK.BSDRefinada

/-- The Krull-topology stabilizer proof in Mathlib uses the finite extension
adjoin{a}, so the coordinate orbit is locally constant. -/
theorem coordinate_orbit_locallyConstant (a : AlgebraicClosure ℚ) :
    IsLocallyConstant (fun σ : absoluteGaloisGroup ℚ => gal σ a) := by
  change IsLocallyConstant (fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ => σ a)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have hOpen : IsOpen (MulAction.stabilizer ((AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) a :
      Set ((AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))) := stabilizer_isOpen_of_isIntegral (K:=ℚ) a
  have hU := hOpen.preimage (continuous_const.mul continuous_id :
    Continuous (fun τ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) => σ⁻¹*τ))
  have hm : σ ∈ (fun τ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) => σ⁻¹*τ) ⁻¹'
      (MulAction.stabilizer ((AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) a :
        Set ((AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))) := by simp
  filter_upwards [hU.mem_nhds hm] with τ hτ
  change (σ⁻¹*τ) • a = a at hτ
  have hh := congrArg (fun x : AlgebraicClosure ℚ => σ • x) hτ
  change τ • a = σ • a
  calc
    τ • a = (σ * (σ⁻¹ * τ)) • a := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    _ = σ • ((σ⁻¹ * τ) • a) := mul_smul _ _ _
    _ = σ • a := hh

theorem point_orbit_locallyConstant (E : WeierstrassCurve ℚ) (Q : PontosBar E ℚ) :
    IsLocallyConstant (fun σ : absoluteGaloisGroup ℚ => acao E σ Q) := by
  cases Q with
  | zero =>
    rw [IsLocallyConstant.iff_eventually_eq]
    intro σ
    exact Filter.Eventually.of_forall (fun τ => by rfl)
  | some x y h =>
    rw [IsLocallyConstant.iff_eventually_eq]
    intro σ
    filter_upwards [(coordinate_orbit_locallyConstant x).eventually_eq σ,
      (coordinate_orbit_locallyConstant y).eventually_eq σ] with τ hx hy
    unfold acao
    rw [WeierstrassCurve.Affine.Point.map_some,WeierstrassCurve.Affine.Point.map_some]
    congr 1

theorem action_mul (E : WeierstrassCurve ℚ) (σ τ : absoluteGaloisGroup ℚ)
    (Q : PontosBar E ℚ) :
    acao E (σ*τ) Q = acao E σ (acao E τ Q) := by
  unfold acao
  rw [WeierstrassCurve.Affine.Point.map_map]
  rfl

theorem continuous_coboundary (E : WeierstrassCurve ℚ) (Q : PontosBar E ℚ) :
    ∃ c : cociclos E, ∀ σ : absoluteGaloisGroup ℚ,
      (c : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ Q-Q := by
  let f := fun σ : absoluteGaloisGroup ℚ => acao E σ Q-Q
  have hf : IsLocallyConstant f := (point_orbit_locallyConstant E Q).sub (IsLocallyConstant.const Q)
  refine ⟨⟨f,hf,?_⟩,fun _ => rfl⟩
  intro σ τ
  dsimp [f]
  rw [action_mul,map_sub]
  abel

theorem h1_kummer_lift_of_division (E : WeierstrassCurve ℚ) (n : ℕ)
    (division : ∀ m : PontosBar E ℚ, ∃ q : PontosBar E ℚ, n • q = m)
    (a : H1 E) (ha : n • a = 0) :
    ∃ g : cociclos E, (∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) ∧
      QuotientAddGroup.mk' (cobordos E) g = a :=
  ATK.BSDEllipticKummerLift.h1_torsion_lifts_to_elliptic_n_cocycle E n division
    (continuous_coboundary E) a ha
#print axioms coordinate_orbit_locallyConstant
#print axioms point_orbit_locallyConstant
#print axioms action_mul
#print axioms continuous_coboundary
#print axioms h1_kummer_lift_of_division
end ATK.BSDEllipticCoboundaryContinuity

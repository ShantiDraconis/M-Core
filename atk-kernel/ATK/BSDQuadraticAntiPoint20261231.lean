import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Galois.Infinite

/-! Actual signed-point descent for the quadratic GZK route. The anti-invariant
coordinates are recovered over ℚ without postulating a Heegner point or rank.
The nonzero sign direction is distinct from the rational fixed-point direction. -/
namespace ATK.BSDQuadraticAntiPoint
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [Algebra ℚ K] [IsGalois ℚ K] [DecidableEq K] [CharZero K]
variable (σ : K ≃ₐ[ℚ] K)

/-- Recover the base-field scalar from the two actual Galois automorphisms. -/
private theorem descend_scalar
    (hg : ∀ τ : K ≃ₐ[ℚ] K, τ = (1 : K ≃ₐ[ℚ] K) ∨ τ = σ)
    {a : K} (ha : σ a = a) : ∃ b : ℚ, algebraMap ℚ K b = a := by
  apply IntermediateField.mem_bot.mp
  apply (InfiniteGalois.mem_bot_iff_fixed a).mpr
  intro τ
  rcases hg τ with rfl | rfl
  · rfl
  · exact ha

/-- The completed ordinate of an anti-invariant point is anti-invariant,
including the mixed a₁x and a₃ terms of the original Weierstrass equation. -/
theorem anti_point_coordinates (W : WeierstrassCurve ℚ) {x y : K}
    (h : (W⁄K).Nonsingular x y)
    (ha : Point.map (W' := W.toAffine) σ.toAlgHom (Point.some x y h) = -Point.some x y h) :
    σ x = x ∧ σ (2*y + algebraMap ℚ K W.a₁*x + algebraMap ℚ K W.a₃) =
      -(2*y + algebraMap ℚ K W.a₁*x + algebraMap ℚ K W.a₃) := by
  rw [Point.map_some, Point.neg_some, Point.some.injEq] at ha
  have hy : σ y = -y - algebraMap ℚ K W.a₁*x - algebraMap ℚ K W.a₃ := by
    exact ha.2
  have hx : σ x = x := ha.1
  refine ⟨hx, ?_⟩
  simp only [map_add, map_mul, map_ofNat, σ.commutes, hx, hy]
  ring

/-- A nontrivial quadratic sign direction detects precisely the rational
coordinate pair on the completed-square twist. No rank assumption is used. -/
theorem complete_twist_coordinates (W : WeierstrassCurve ℚ) {x y u : K}
    (hu : u ≠ 0) (hs : σ u = -u)
    (hg : ∀ τ : K ≃ₐ[ℚ] K, τ = (1 : K ≃ₐ[ℚ] K) ∨ τ = σ)
    (h : (W⁄K).Nonsingular x y)
    (ha : Point.map (W' := W.toAffine) σ.toAlgHom (Point.some x y h) = -Point.some x y h) :
    ∃ d x₀ y₀ : ℚ, d ≠ 0 ∧ algebraMap ℚ K d = u^2 ∧
      algebraMap ℚ K x₀ = x ∧
      u * algebraMap ℚ K y₀ = 2*y + algebraMap ℚ K W.a₁*x + algebraMap ℚ K W.a₃ ∧
      d*y₀^2 = 4*x₀^3 + W.b₂*x₀^2 + 2*W.b₄*x₀ + W.b₆ := by
  obtain ⟨hx, hy⟩ := anti_point_coordinates σ W h ha
  let Y := 2*y + algebraMap ℚ K W.a₁*x + algebraMap ℚ K W.a₃
  have hY : σ Y = -Y := hy
  have hd : σ (u^2) = u^2 := by rw [map_pow, hs]; ring
  have hz : σ (Y/u) = Y/u := by rw [map_div₀, hY, hs, neg_div_neg_eq]
  obtain ⟨d, hd⟩ := descend_scalar σ hg hd
  obtain ⟨x₀, hx₀⟩ := descend_scalar σ hg hx
  obtain ⟨y₀, hy₀⟩ := descend_scalar σ hg hz
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hd
    exact (pow_ne_zero 2 hu) hd.symm
  have hY₀ : u * algebraMap ℚ K y₀ = Y := by
    rw [hy₀]
    field_simp
  refine ⟨d, x₀, y₀, hd0, hd, hx₀, hY₀, ?_⟩
  apply (algebraMap ℚ K).injective
  simp only [map_mul, map_pow, map_add, map_ofNat, hd, hx₀]
  rw [← mul_pow u (algebraMap ℚ K y₀), hY₀]
  have he := h.1
  rw [equation_iff] at he
  change y^2 + algebraMap ℚ K W.a₁*x*y + algebraMap ℚ K W.a₃*y =
    x^3 + algebraMap ℚ K W.a₂*x^2 + algebraMap ℚ K W.a₄*x + algebraMap ℚ K W.a₆ at he
  dsimp [Y]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  linear_combination 4 * he

/-- Conversely, a rational point on the completed-square twist reconstructs
an actual anti-invariant elliptic-curve point, including its signed ordinate.
The point at infinity is independently fixed by negation. -/
theorem reconstruct_twist_point (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {u : K} (hs : σ u = -u) (d x₀ y₀ : ℚ)
    (hd : algebraMap ℚ K d = u^2)
    (he : d*y₀^2 = 4*x₀^3 + W.b₂*x₀^2 + 2*W.b₄*x₀ + W.b₆) :
    ∃ (y : K) (h : (W⁄K).Nonsingular (algebraMap ℚ K x₀) y),
      2*y + algebraMap ℚ K W.a₁*algebraMap ℚ K x₀ + algebraMap ℚ K W.a₃ =
        u * algebraMap ℚ K y₀ ∧
      Point.map (W' := W.toAffine) σ.toAlgHom
        (Point.some (algebraMap ℚ K x₀) y h) =
          -Point.some (algebraMap ℚ K x₀) y h := by
  let x : K := algebraMap ℚ K x₀
  let y : K := (u * algebraMap ℚ K y₀ - algebraMap ℚ K W.a₁*x - algebraMap ℚ K W.a₃)/2
  have hY : 2*y + algebraMap ℚ K W.a₁*x + algebraMap ℚ K W.a₃ =
      u * algebraMap ℚ K y₀ := by dsimp [y]; ring
  have heK := congrArg (algebraMap ℚ K) he
  simp only [map_mul, map_pow, map_add, map_ofNat, hd] at heK
  change u^2 * (algebraMap ℚ K y₀)^2 =
    4*x^3 + algebraMap ℚ K W.b₂*x^2 + 2*algebraMap ℚ K W.b₄*x +
      algebraMap ℚ K W.b₆ at heK
  rw [← mul_pow, ← hY] at heK
  have hE : (W⁄K).Equation x y := by
    rw [equation_iff]
    change y^2 + algebraMap ℚ K W.a₁*x*y + algebraMap ℚ K W.a₃*y =
      x^3 + algebraMap ℚ K W.a₂*x^2 + algebraMap ℚ K W.a₄*x + algebraMap ℚ K W.a₆
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      map_add, map_mul, map_pow, map_ofNat] at heK
    linear_combination heK / 4
  have hΔ : (W⁄K).Δ ≠ 0 := by
    change (W.map (algebraMap ℚ K)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (_root_.map_ne_zero (algebraMap ℚ K)).mpr (W.Δ'.ne_zero)
  have hn : (W⁄K).Nonsingular x y := (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hE
  refine ⟨y, hn, hY, ?_⟩
  rw [Point.map_some, Point.neg_some, Point.some.injEq]
  refine ⟨σ.commutes x₀, ?_⟩
  change σ y = -y - algebraMap ℚ K W.a₁*x - algebraMap ℚ K W.a₃
  dsimp [y, x]
  simp only [map_div₀, map_sub, map_mul, map_ofNat, σ.commutes, hs]
  ring

/-- A vanishing completed ordinate is exactly geometric 2-torsion, not a
nontrivial signed Heegner direction. This prevents false witness detection. -/
theorem completed_ordinate_zero_iff_double_zero (W : WeierstrassCurve ℚ) {x y : K}
    (h : (W⁄K).Nonsingular x y) :
    2*y + algebraMap ℚ K W.a₁*x + algebraMap ℚ K W.a₃ = 0 ↔
      Point.some x y h + Point.some x y h = 0 := by
  constructor
  · intro hY
    apply Point.add_self_of_Y_eq
    change y = -y - algebraMap ℚ K W.a₁*x - algebraMap ℚ K W.a₃
    linear_combination hY
  · intro h2
    have hneg : Point.some x y h = - Point.some x y h := eq_neg_of_add_eq_zero_left h2
    rw [Point.neg_some, Point.some.injEq] at hneg
    have hy : y = -y - algebraMap ℚ K W.a₁*x - algebraMap ℚ K W.a₃ := hneg.2
    linear_combination hy

/-- Construct, rather than assume, the signed coordinate and nonsquare
parameter from any actual degree-two Galois extension. The parameter is
fixed by the field and the choice of a moved element, not the BSD target. -/
theorem quadratic_sign_parameter [FiniteDimensional ℚ K]
    (hdeg : Module.finrank ℚ K = 2) :
    ∃ (τ : K ≃ₐ[ℚ] K) (u : K) (d : ℚ),
      τ ≠ 1 ∧ (∀ ρ : K ≃ₐ[ℚ] K, ρ = 1 ∨ ρ = τ) ∧
      u ≠ 0 ∧ τ u = -u ∧ algebraMap ℚ K d = u^2 ∧
      ¬ ∃ r : ℚ, d = r^2 := by
  have hc : Nat.card (K ≃ₐ[ℚ] K) = 2 := (IsGalois.card_aut_eq_finrank ℚ K).trans hdeg
  obtain ⟨τ, hτ, huniq⟩ := (Nat.card_eq_two_iff' (1 : K ≃ₐ[ℚ] K)).mp hc
  have hg (ρ : K ≃ₐ[ℚ] K) : ρ = 1 ∨ ρ = τ := by
    by_cases h : ρ = 1
    · exact Or.inl h
    · exact Or.inr (huniq ρ h)
  have hinv (a : K) : τ (τ a) = a := by
    rcases hg (τ.trans τ) with h | h
    · exact congrArg (fun ρ : K ≃ₐ[ℚ] K => ρ a) h
    · have h₁ : τ (τ a) = τ a := congrArg (fun ρ : K ≃ₐ[ℚ] K => ρ a) h
      exact h₁.trans (τ.injective h₁)
  have hm : ∃ a : K, τ a ≠ a := by
    by_contra! hn
    apply hτ
    ext a
    exact hn a
  obtain ⟨a, ha⟩ := hm
  let u : K := a - τ a
  have hu : u ≠ 0 := sub_ne_zero.mpr ha.symm
  have hsu : τ u = -u := by
    dsimp [u]
    rw [map_sub, hinv]
    ring
  have hdFix : τ (u^2) = u^2 := by rw [map_pow, hsu]; ring
  obtain ⟨d, hd⟩ := descend_scalar τ hg hdFix
  refine ⟨τ, u, d, hτ, hg, hu, hsu, hd, ?_⟩
  rintro ⟨r, hr⟩
  have hsq : u^2 = (algebraMap ℚ K r)^2 := by rw [← hd, hr, map_pow]
  have hfix : τ u = u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rw [h, τ.commutes]
    · rw [h, map_neg, τ.commutes]
  apply hu
  rw [hsu] at hfix
  linear_combination -hfix / 2

#print axioms anti_point_coordinates
#print axioms complete_twist_coordinates
#print axioms reconstruct_twist_point
#print axioms completed_ordinate_zero_iff_double_zero
#print axioms quadratic_sign_parameter
end ATK.BSDQuadraticAntiPoint

import ATK.BSDEllipticCoboundaryContinuity20261230
import Mathlib.FieldTheory.Galois.Infinite
open Field Classical
open WeierstrassCurve
namespace ATK.BSDEllipticKummerGeometry
open ATK.BSDRefinada ATK.BSDEllipticCoboundaryContinuity

/-- Rational descent on the actual geometric point group, without a finite
extension hypothesis. The absolute Galois fixed field is Q. -/
theorem fixed_geometric_points_are_rational (E : WeierstrassCurve ℚ)
    (b : PontosBar E ℚ) (hb : ∀ σ : absoluteGaloisGroup ℚ, acao E σ b = b) :
    b ∈ Set.range (Affine.Point.baseChange (W' := E) ℚ (AlgebraicClosure ℚ)) := by
  cases b with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hσ : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ x = x ∧ σ y = y := by
      intro σ
      have he := hb σ
      unfold acao at he
      rw [Affine.Point.map_some, Affine.Point.some.injEq] at he
      exact he
    have hx : x ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
      (InfiniteGalois.mem_bot_iff_fixed x).mpr fun σ => (hσ σ).1
    have hy : y ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
      (InfiniteGalois.mem_bot_iff_fixed y).mpr fun σ => (hσ σ).2
    obtain ⟨x₀, rfl⟩ := IntermediateField.mem_bot.mp hx
    obtain ⟨y₀, rfl⟩ := IntermediateField.mem_bot.mp hy
    have h₀ : (Affine.baseChange E ℚ).Nonsingular x₀ y₀ :=
      ((Affine.baseChange E ℚ).baseChange_nonsingular
        (f := Algebra.ofId ℚ (AlgebraicClosure ℚ))
        (Algebra.ofId ℚ (AlgebraicClosure ℚ)).injective x₀ y₀).mp h
    exact ⟨.some x₀ y₀ h₀, rfl⟩

/-- Every nonempty geometric division fiber is a translate of E[n]. -/
noncomputable def divisionFiberEquiv (E : WeierstrassCurve ℚ) (n : ℕ)
    (P Q : PontosBar E ℚ) (hQ : n • Q = P) :
    {T : PontosBar E ℚ // n • T = 0} ≃ {X : PontosBar E ℚ // n • X = P} where
  toFun T := ⟨Q + T.val, by rw [nsmul_add,hQ,T.property,add_zero]⟩
  invFun X := ⟨X.val - Q, by rw [nsmul_sub,X.property,hQ,sub_self]⟩
  left_inv T := Subtype.ext (by simp)
  right_inv X := Subtype.ext (by simp)

/-- The number of points in an inhabited fiber is the cardinality of E[n].
No unsupported n² assertion is made here. -/
theorem divisionFiber_card (E : WeierstrassCurve ℚ) (n : ℕ)
    (P Q : PontosBar E ℚ) (hQ : n • Q = P) :
    Nat.card {X : PontosBar E ℚ // n • X = P} =
      Nat.card {T : PontosBar E ℚ // n • T = 0} :=
  Nat.card_congr (divisionFiberEquiv E n P Q hQ).symm

/-- The coboundary of a division point of a Galois-fixed point takes values
in the geometric kernel of multiplication by n. -/
theorem kummer_cocycle_n_torsion (E : WeierstrassCurve ℚ) (n : ℕ)
    (P Q : PontosBar E ℚ) (hQ : n • Q = P)
    (hP : ∀ σ : absoluteGaloisGroup ℚ, acao E σ P = P) :
    ∃ c : cociclos E, (∀ σ, (c : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ =
      acao E σ Q - Q) ∧ (∀ σ, n • (c : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) := by
  obtain ⟨c,hc⟩ := continuous_coboundary E Q
  refine ⟨c,hc,?_⟩
  intro σ
  rw [hc,nsmul_sub,← map_nsmul,hQ,hP σ,sub_self]

/-- Different division points change the Kummer cocycle by a coboundary
of an actual n-torsion point, not merely by an E-valued coboundary. -/
theorem kummer_choice_difference (E : WeierstrassCurve ℚ) (n : ℕ)
    (P Q R : PontosBar E ℚ) (hQ : n • Q = P) (hR : n • R = P) :
    ∃ T : PontosBar E ℚ, n • T = 0 ∧
      ∀ σ : absoluteGaloisGroup ℚ,
        (acao E σ Q - Q) - (acao E σ R - R) = acao E σ T - T := by
  refine ⟨Q-R, by rw [nsmul_sub,hQ,hR,sub_self],?_⟩
  intro σ
  rw [map_sub]
  abel

/-- Exact kernel of the Kummer class on geometric fixed points:
a division coboundary is an E[n]-coboundary iff there is a fixed division point. -/
theorem kummer_kernel_iff_fixed_division (E : WeierstrassCurve ℚ) (n : ℕ)
    (P Q : PontosBar E ℚ) (hQ : n • Q = P) :
    (∃ T : PontosBar E ℚ, n • T = 0 ∧
      ∀ σ : absoluteGaloisGroup ℚ, acao E σ Q-Q = acao E σ T-T) ↔
    ∃ R : PontosBar E ℚ, n • R = P ∧
      ∀ σ : absoluteGaloisGroup ℚ, acao E σ R = R := by
  constructor
  · rintro ⟨T,hT,hc⟩
    refine ⟨Q-T,by rw [nsmul_sub,hQ,hT,sub_zero],?_⟩
    intro σ
    rw [map_sub]
    have h := hc σ
    calc
      acao E σ Q - acao E σ T = (acao E σ Q-Q) - (acao E σ T-T) + (Q-T) := by abel
      _ = Q-T := by rw [h,sub_self,zero_add]
  · rintro ⟨R,hR,hfix⟩
    refine ⟨Q-R,by rw [nsmul_sub,hQ,hR,sub_self],?_⟩
    intro σ
    rw [map_sub,hfix σ]
    abel

#print axioms fixed_geometric_points_are_rational
#print axioms divisionFiberEquiv
#print axioms divisionFiber_card
#print axioms kummer_cocycle_n_torsion
#print axioms kummer_choice_difference
#print axioms kummer_kernel_iff_fixed_division
end ATK.BSDEllipticKummerGeometry

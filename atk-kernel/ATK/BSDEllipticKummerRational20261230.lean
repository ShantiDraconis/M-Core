import ATK.BSDEllipticKummerGeometry20261230
open Field Classical WeierstrassCurve
namespace ATK.BSDEllipticKummerRational
open ATK.BSDRefinada ATK.BSDEllipticKummerGeometry

/-- Rational points really lie in the fixed points of the actual Galois action. -/
theorem rational_point_fixed (E : WeierstrassCurve ℚ)
    (P : (Affine.baseChange E ℚ).Point) (σ : absoluteGaloisGroup ℚ) :
    acao E σ (Affine.Point.baseChange (W' := E) ℚ (AlgebraicClosure ℚ) P) =
      Affine.Point.baseChange (W' := E) ℚ (AlgebraicClosure ℚ) P := by
  unfold acao
  exact Affine.Point.map_baseChange (W' := E) ((gal σ).restrictScalars ℚ).toAlgHom P

/-- Kernel statement on actual rational points. A Kummer cocycle of a division
point is trivial modulo E[n]-coboundaries precisely for n-divisible rational points. -/
theorem kummer_kernel_rational (E : WeierstrassCurve ℚ) (n : ℕ)
    (P : (Affine.baseChange E ℚ).Point) (Q : PontosBar E ℚ)
    (hQ : n • Q = Affine.Point.baseChange (W' := E) ℚ (AlgebraicClosure ℚ) P) :
    (∃ T : PontosBar E ℚ, n • T = 0 ∧
      ∀ σ : absoluteGaloisGroup ℚ, acao E σ Q-Q = acao E σ T-T) ↔
      ∃ R : (Affine.baseChange E ℚ).Point, n • R = P := by
  let b := Affine.Point.baseChange (W' := E) ℚ (AlgebraicClosure ℚ)
  rw [kummer_kernel_iff_fixed_division E n (b P) Q hQ]
  constructor
  · rintro ⟨X,hX,hfix⟩
    obtain ⟨R,hR⟩ := fixed_geometric_points_are_rational E X hfix
    refine ⟨R,?_⟩
    apply Affine.Point.map_injective (W' := E) (Algebra.ofId ℚ (AlgebraicClosure ℚ))
    change b (n • R) = b P
    rw [map_nsmul,hR,hX]
  · rintro ⟨R,hR⟩
    refine ⟨b R,by rw [←map_nsmul,hR],?_⟩
    intro σ
    exact rational_point_fixed E R σ

/-- Exact injectivity criterion: equal Kummer cohomology classes of two rational
points differ by an n-multiple in the real rational point group. -/
theorem kummer_same_class_iff (E : WeierstrassCurve ℚ) (n : ℕ)
    (P P' : (Affine.baseChange E ℚ).Point) (Q Q' : PontosBar E ℚ)
    (hQ : n • Q = Affine.Point.baseChange (W' := E) ℚ (AlgebraicClosure ℚ) P)
    (hQ' : n • Q' = Affine.Point.baseChange (W' := E) ℚ (AlgebraicClosure ℚ) P') :
    (∃ T : PontosBar E ℚ, n • T = 0 ∧ ∀ σ : absoluteGaloisGroup ℚ,
      (acao E σ Q-Q) - (acao E σ Q'-Q') = acao E σ T-T) ↔
      ∃ R : (Affine.baseChange E ℚ).Point, n • R = P-P' := by
  have hD : n • (Q-Q') = Affine.Point.baseChange (W' := E) ℚ (AlgebraicClosure ℚ) (P-P') := by
    rw [nsmul_sub,hQ,hQ',map_sub]
  rw [←kummer_kernel_rational E n (P-P') (Q-Q') hD]
  constructor <;> rintro ⟨T,hT,h⟩ <;> refine ⟨T,hT,?_⟩ <;> intro σ
  · rw [map_sub]
    calc
      acao E σ Q - acao E σ Q' - (Q-Q') =
        (acao E σ Q-Q) - (acao E σ Q'-Q') := by abel
      _ = acao E σ T-T := h σ
  · have hs := h σ
    rw [map_sub] at hs
    calc
      (acao E σ Q-Q) - (acao E σ Q'-Q') =
        acao E σ Q - acao E σ Q' - (Q-Q') := by abel
      _ = acao E σ T-T := hs

#print axioms rational_point_fixed
#print axioms kummer_kernel_rational
#print axioms kummer_same_class_iff
end ATK.BSDEllipticKummerRational

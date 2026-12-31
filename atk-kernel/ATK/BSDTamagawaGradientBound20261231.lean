import ATK.BSDTamagawaDiscriminantIdeal20261231
import ATK.BSDEllipticValuationComplement20261230

namespace ATK.BSDTamagawaGradientBound
open WeierstrassCurve WeierstrassCurve.Affine
open ATK.BSDTamagawaDiscriminantIdeal
open ATK.BSDEllipticValuationComplement
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ)

private theorem gradient_at_origin (E : WeierstrassCurve F)
    (hW : IntegralCoefficients v E) (h6 : E.a₆=0) :
    v E.Δ ≤ max (v E.a₃) (v E.a₄) := by
  let S := v.valuationSubring.toSubring
  have ha1 : E.a₁ ∈ S := hW.a1
  have ha2 : E.a₂ ∈ S := hW.a2
  have ha3 : E.a₃ ∈ S := hW.a3
  have ha4 : E.a₄ ∈ S := hW.a4
  have hb2 : E.b₂ ∈ S := S.add_mem (S.pow_mem ha1 2) (S.mul_mem (natCast_mem S 4) ha2)
  have hb4 : E.b₄ ∈ S := S.add_mem (S.mul_mem (natCast_mem S 2) ha4) (S.mul_mem ha1 ha3)
  have hL : lhsCoeff E ∈ S := S.add_mem (S.sub_mem (S.sub_mem
    (S.mul_mem (S.pow_mem hb2 2) (S.sub_mem (S.mul_mem ha1 ha4) (S.mul_mem ha2 ha3)))
    (S.mul_mem (S.mul_mem (natCast_mem S 8) ha1) (S.pow_mem hb4 2)))
    (S.mul_mem (natCast_mem S 27) (S.pow_mem ha3 3)))
    (S.mul_mem (S.mul_mem (S.mul_mem (natCast_mem S 9) hb2) hb4) ha3)
  have hR : rhsCoeff E ∈ S := S.sub_mem (S.mul_mem (S.pow_mem hb2 2) ha4)
    (S.mul_mem (natCast_mem S 16) (S.pow_mem hb4 2))
  have hL' : v (lhsCoeff E) ≤ 1 := hL
  have hR' : v (rhsCoeff E) ≤ 1 := hR
  rw [discriminant_in_gradient_ideal E h6]
  apply v.map_add_le
  · rw [v.map_mul]
    exact (mul_le_of_le_one_right zero_le hL').trans (le_max_left _ _)
  · rw [v.map_mul]
    exact (mul_le_of_le_one_right zero_le hR').trans (le_max_right _ _)

/-- For every integral affine point, even at bad reduction, one partial
derivative has valuation at least the discriminant valuation. -/
theorem gradient_bound (W : Affine F) (hW : IntegralCoefficients v W)
    {x y : F} (h : W.Equation x y) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    v W.Δ ≤ v (2*y+W.a₁*x+W.a₃) ∨
      v W.Δ ≤ v (3*x^2+2*W.a₂*x+W.a₄-W.a₁*y) := by
  let C : VariableChange F := ⟨1,x,0,y⟩
  let E := C • W
  have h1 : E.a₁ = W.a₁ := by simp [E,C,variableChange_a₁]
  have h2 : E.a₂ = W.a₂+3*x := by simp [E,C,variableChange_a₂]
  have h3 : E.a₃ = 2*y+W.a₁*x+W.a₃ := by
    simp [E,C,variableChange_a₃]
    ring
  have h4 : E.a₄ = 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y := by
    simp [E,C,variableChange_a₄]
    ring
  have h6 : E.a₆=0 := (E.toAffine.equation_zero).mp ((W.equation_iff_variableChange x y).mp h)
  have hΔ : E.Δ = W.Δ := by simp [E,C,variableChange_Δ]
  let S := v.valuationSubring.toSubring
  have ha1 : W.a₁ ∈ S := hW.a1
  have ha2 : W.a₂ ∈ S := hW.a2
  have ha3 : W.a₃ ∈ S := hW.a3
  have ha4 : W.a₄ ∈ S := hW.a4
  have hxs : x ∈ S := hx
  have hys : y ∈ S := hy
  have hE : IntegralCoefficients v E := by
    constructor
    · rw [h1]; exact hW.a1
    · rw [h2]; exact S.add_mem ha2 (S.mul_mem (natCast_mem S 3) hxs)
    · rw [h3]; exact S.add_mem (S.add_mem (S.mul_mem (natCast_mem S 2) hys)
        (S.mul_mem ha1 hxs)) ha3
    · rw [h4]; exact S.sub_mem (S.add_mem (S.add_mem
        (S.mul_mem (natCast_mem S 3) (S.pow_mem hxs 2))
        (S.mul_mem (S.mul_mem (natCast_mem S 2) ha2) hxs)) ha4) (S.mul_mem ha1 hys)
    · rw [h6]; simp
  have hh := gradient_at_origin v E hE h6
  rw [hΔ,h3,h4] at hh
  exact le_max_iff.mp hh

#print axioms gradient_at_origin
#print axioms gradient_bound
end ATK.BSDTamagawaGradientBound

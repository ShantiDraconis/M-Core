import NativeEulerPolynomial555
import Mathlib.FieldTheory.Finite.Basic
open WeierstrassCurve
namespace SGD.BSD.E27Inert
noncomputable section
def E27 (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0,0,1,0,-7⟩
theorem E27_delta (R : Type*) [CommRing R] : (E27 R).Δ= -(3:R)^9 := by
  norm_num [E27,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
theorem E27_c4 (R : Type*) [CommRing R] : (E27 R).c₄=0 := by
  norm_num [E27,c₄,b₂,b₄]
theorem cube_inverse (F : Type*) [Field F] [Fintype F]
    (h : Fintype.card F % 3 = 2) (x : F) :
    x^(3*(2*(Fintype.card F/3)+1))=x := by
  by_cases hx : x=0
  · rw [hx,zero_pow (by omega)]
  · have he : 3*(2*(Fintype.card F/3)+1)=2*(Fintype.card F-1)+1 := by omega
    rw [he,pow_succ,mul_comm 2 (Fintype.card F-1),pow_mul,FiniteField.pow_card_sub_one_eq_one x hx,one_pow,one_mul]
def cubeEquiv (F : Type*) [Field F] [Fintype F]
    (h : Fintype.card F % 3 = 2) : F ≃ F where
  toFun x := x^3
  invFun x := x^(2*(Fintype.card F/3)+1)
  left_inv x := by dsimp; rw [←pow_mul]; exact cube_inverse F h x
  right_inv x := by dsimp; rw [←pow_mul,mul_comm]; exact cube_inverse F h x
theorem E27_equation (F : Type*) [CommRing F] (x y : F) :
    (E27 F).toAffine.Equation x y ↔ x^3=y^2+y+7 := by
  rw [Affine.equation_iff]
  simp [E27]
  constructor <;> intro h <;> linear_combination -h
def E27_affineEquiv (F : Type*) [Field F] [Fintype F]
    (h : Fintype.card F % 3 = 2) :
    {xy : F × F // (E27 F).toAffine.Equation xy.1 xy.2} ≃ F where
  toFun p := p.1.2
  invFun y := ⟨((cubeEquiv F h).symm (y^2+y+7),y), by
    apply (E27_equation F _ _).mpr
    exact (cubeEquiv F h).apply_symm_apply _⟩
  left_inv := by
    rintro ⟨⟨x,y⟩,hxy⟩
    apply Subtype.ext
    change ((cubeEquiv F h).symm (y^2+y+7),y) = (x,y)
    apply Prod.ext
    · dsimp
      have he := (E27_equation F x y).mp hxy
      change (cubeEquiv F h).symm (y^2+y+7) = x
      rw [←he]
      exact (cubeEquiv F h).symm_apply_apply x
    · rfl
  right_inv _ := rfl
theorem E27_inert_point_card (F : Type*) [Field F] [Fintype F]
    [(E27 F).IsElliptic] (h : Fintype.card F % 3 = 2) :
    Nat.card (E27 F).toAffine.Point = Fintype.card F + 1 := by
  classical
  have hc := Nat.card_congr ((E27 F).toAffine.pointEquiv.trans
    ((E27_affineEquiv F h).optionCongr))
  change Nat.card (E27 F).toAffine.Point = Nat.card (Option F) at hc
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_option]
#print axioms E27_delta
#print axioms E27_c4
#print axioms cube_inverse
#print axioms cubeEquiv
#print axioms E27_equation
#print axioms E27_affineEquiv
#print axioms E27_inert_point_card
end
end SGD.BSD.E27Inert

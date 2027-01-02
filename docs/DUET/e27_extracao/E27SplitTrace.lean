import E27Local
import NativeSplitCoefficients555
open WeierstrassCurve IsDedekindDomain NumberField ArithmeticFunction
open IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial BigOperators
namespace SGD.BSD.E27SplitTrace
open SGD.BSD.E27Inert SGD.BSD.E27Local
open SGD.BSD.NativeEulerPolynomial555 SGD.BSD.NativeEulerCoefficients555
noncomputable section
variable (F : Type*) [Field F]
theorem E27_square_equation (h2 : (2:F)≠0) (x y : F) :
    (E27 F).toAffine.Equation x y ↔ (2*y+1)^2 = 4*x^3-27 := by
  rw [E27_equation]
  constructor
  · intro h
    linear_combination -4*h
  · intro h
    have ht : (4:F)*(x^3-(y^2+y+7))=0 := by linear_combination -h
    have h4 : (4:F)≠0 := by
      rw [show (4:F)=(2:F)^2 by ring]
      exact pow_ne_zero _ h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left h4)
def E27_square_affineEquiv (h2 : (2:F)≠0) :
    {xy : F×F // (E27 F).toAffine.Equation xy.1 xy.2} ≃
    Σ x : F, {z : F // z^2=4*x^3-27} where
  toFun p := ⟨p.1.1,⟨2*p.1.2+1,(E27_square_equation F h2 _ _).mp p.2⟩⟩
  invFun p := ⟨(p.1,(p.2.1-1)/2),by
    apply (E27_square_equation F h2 _ _).mpr
    have h : 2*((p.2.1-1)/2)+1=p.2.1 := by field_simp <;> ring
    rw [h]; exact p.2.2⟩
  left_inv := by
    rintro ⟨⟨x,y⟩,h⟩
    apply Subtype.ext
    change (x,(2*y+1-1)/2)=(x,y)
    congr 1
    field_simp <;> ring
  right_inv := by
    rintro ⟨x,⟨z,h⟩⟩
    have he : 2*((z-1)/2)+1=z := by field_simp <;> ring
    change (⟨x,⟨2*((z-1)/2)+1,_⟩⟩ : Σ x : F,{z : F // z^2=4*x^3-27}) = ⟨x,⟨z,h⟩⟩
    simp only [he]
variable [Fintype F] [DecidableEq F]
theorem E27_trace_exact [(E27 F).IsElliptic] (hc : ringChar F ≠ 2) :
    (Nat.card (E27 F).toAffine.Point:ℤ) =
      Fintype.card F+1+∑ x : F, quadraticChar F (4*x^3-27) := by
  classical
  have h2 := Ring.two_ne_zero (R:=F) hc
  let S := Σ x : F, {z : F // z^2=4*x^3-27}
  have hcount := Nat.card_congr ((E27 F).toAffine.pointEquiv.trans
    ((E27_square_affineEquiv F h2).optionCongr))
  change Nat.card (E27 F).toAffine.Point = Nat.card (Option S) at hcount
  rw [hcount,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma]
  push_cast
  have hterm (x : F) :
      (Fintype.card {z : F // z^2=4*x^3-27}:ℤ) = quadraticChar F (4*x^3-27)+1 := by
    have h := quadraticChar_card_sqrts hc (4*x^3-27)
    rw [Set.toFinset_card] at h
    convert h using 1
    congr 1
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp
  ring
section Native
variable (p : Nat.Primes)
local notation "D" => (adicCompletionIntegers ℚ (primePlace p))
local notation "K" => (adicCompletion ℚ (primePlace p))
local notation "κ" => (ResidueField D)
local instance : Fact p.val.Prime := ⟨p.property⟩
local instance : Fintype κ := Fintype.ofEquiv (ZMod p.val) (residueIso p).symm.toEquiv
local instance : DecidableEq κ := Classical.decEq κ
local instance : (E27 K).IsMinimal D := E27_global_minimal p

theorem native_E27_trace_polynomial (hp2 : p.val≠2) (hp3 : p.val≠3) :
    (E27 K).localPolynomial D =
      1 + C (∑ x : κ, quadraticChar κ (4*x^3-27))*X + C (p.val:ℤ)*X^2 := by
  classical
  letI := E27_nonsing p hp3
  have hcard : (Nat.card (((E27 K).minimal D).reduction D).toAffine.Point:ℤ)
      = p.val+1+∑ x : κ, quadraticChar κ (4*x^3-27) := by
    rw [SGD.BSD.NativeEulerReduction555.selected_reduction_card D (E27 K) (E27_delta_ne p),
      E27_reduction,E27_trace_exact κ (residue_char_ne_two p hp2),residue_card]
  unfold localPolynomial
  simp only [if_pos (E27_selected_good p hp3)]
  rw [hcard,residue_natCard]
  have h : (p.val:ℤ)+1 - ((p.val:ℤ)+1+∑ x : κ,quadraticChar κ (4*x^3-27))
      = -(∑ x : κ,quadraticChar κ (4*x^3-27)) := by ring
  rw [h,map_neg]
  ring
end Native
#print axioms native_E27_trace_polynomial
#print axioms E27_square_equation
#print axioms E27_square_affineEquiv
#print axioms E27_trace_exact
end
end SGD.BSD.E27SplitTrace

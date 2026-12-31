import ATK.BSDEllipticTwoDivisible20261230
import Mathlib.Tactic.LinearCombination
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace ATK.BSDEllipticThreeDivisible
open ATK.BSDEllipticTwoDivisible ATK.BSDEllipticDivisionPolynomialRoot
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem n_divisible_of_x_coordinate (E : WeierstrassCurve K) [E.IsElliptic]
    (n : ℕ) (hn : n ≠ 0)
    (hsep : ∀ z : K, (E.ΨSq (n:ℤ)).eval z=0 → (E.Φ (n:ℤ)).eval z≠0)
    (hcoord : ∀ z w : K, ∀ h : E.toAffine.Nonsingular z w,
      (E.ΨSq (n:ℤ)).eval z≠0 →
      (n • Point.some z w h).xRep = ![(E.Φ (n:ℤ)).eval z / (E.ΨSq (n:ℤ)).eval z, 1])
    (P : E.toAffine.Point) : ∃ Q : E.toAffine.Point, n • Q = P := by
  classical
  cases P with
  | zero => exact ⟨0,by change n • (0 : E.toAffine.Point) = 0; simp⟩
  | some x y h =>
    have hn' : (n:ℤ) ≠ 0 := by exact_mod_cast hn
    obtain ⟨z,hz⟩ := division_equation_has_root E (n:ℤ) hn' x
    have hr : (E.Φ (n:ℤ)).eval z - x*(E.ΨSq (n:ℤ)).eval z = 0 := by
      simpa only [Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C] using hz
    have hd : (E.ΨSq (n:ℤ)).eval z ≠ 0 := by
      intro h0
      rw [h0,mul_zero,sub_zero] at hr
      exact hsep z h0 hr
    obtain ⟨w,hw⟩ := exists_affine_point E z
    let Q : E.toAffine.Point := Point.some z w hw
    have hratio : (E.Φ (n:ℤ)).eval z / (E.ΨSq (n:ℤ)).eval z = x := (div_eq_iff hd).mpr (sub_eq_zero.mp hr)
    have hrep : (n • Q).xRep = (Point.some x y h).xRep := by
      calc
        (n • Q).xRep = ![(E.Φ (n:ℤ)).eval z / (E.ΨSq (n:ℤ)).eval z,1] := hcoord z w hw hd
        _ = (Point.some x y h).xRep := by rw [hratio,Point.xRep_some]
    rcases Point.xRep_eq_xRep_iff.mp hrep with h'|h'
    · exact ⟨Q,h'⟩
    · exact ⟨-Q,by rw [smul_neg,h',neg_neg]⟩

def tripleP (E : WeierstrassCurve K) (x : K) : K :=
  3*x^4+E.b₂*x^3+3*E.b₄*x^2+3*E.b₆*x+E.b₈
def tripleQ (E : WeierstrassCurve K) (x : K) : K :=
  2*x^6+E.b₂*x^5+5*E.b₄*x^4+10*E.b₆*x^3+10*E.b₈*x^2+
  (E.b₂*E.b₈-E.b₄*E.b₆)*x+(E.b₄*E.b₈-E.b₆^2)
def tripleS (E : WeierstrassCurve K) (x : K) : K :=
  2*x*(doubleNum E x)*(x*(doubleDen E x)+doubleNum E x)+
  E.b₂*x*(doubleNum E x)*(doubleDen E x)+
  E.b₄*(x*(doubleDen E x)+doubleNum E x)*(doubleDen E x)+E.b₆*(doubleDen E x)^2

theorem eval_den (E : WeierstrassCurve K) (x : K) : E.Ψ₂Sq.eval x = doubleDen E x := by
  simp [WeierstrassCurve.Ψ₂Sq,doubleDen]
theorem eval_psi_three (E : WeierstrassCurve K) (x : K) : E.Ψ₃.eval x = tripleP E x := by
  simp [WeierstrassCurve.Ψ₃,tripleP]
theorem eval_pre_four (E : WeierstrassCurve K) (x : K) : E.preΨ₄.eval x = tripleQ E x := by
  simp [WeierstrassCurve.preΨ₄,tripleQ]
theorem eval_sq_three (E : WeierstrassCurve K) (x : K) : (E.ΨSq 3).eval x = (tripleP E x)^2 := by
  simp only [E.ΨSq_three,Polynomial.eval_pow,eval_psi_three]
theorem eval_phi_three (E : WeierstrassCurve K) (x : K) :
    (E.Φ 3).eval x = x*(tripleP E x)^2-tripleQ E x*doubleDen E x := by
  simp only [E.Φ_three,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_pow,eval_psi_three,eval_pre_four,eval_den]

theorem tripleP_relation (E : WeierstrassCurve K) (x : K) :
    tripleP E x = x*doubleDen E x-doubleNum E x := by
  unfold tripleP doubleDen doubleNum
  ring

theorem tripleQ_identity (E : WeierstrassCurve K) (x : K) :
    tripleQ E x+(doubleDen E x)^2 = (6*x^2+E.b₂*x+E.b₄)*tripleP E x := by
  unfold tripleQ doubleDen tripleP
  linear_combination x^2*E.b_relation

theorem triple_sum_identity (E : WeierstrassCurve K) (x : K) :
    tripleS E x = 2*x*(tripleP E x)^2-tripleQ E x*doubleDen E x := by
  unfold tripleS tripleP tripleQ doubleNum doubleDen
  linear_combination x^2*(4*x^3+E.b₂*x^2+2*E.b₄*x+E.b₆)*E.b_relation

theorem triple_sep (E : WeierstrassCurve K) [E.IsElliptic] (x : K)
    (hsq : (E.ΨSq 3).eval x=0) : (E.Φ 3).eval x≠0 := by
  rw [eval_sq_three] at hsq
  have hp : tripleP E x=0 := by
    rcases mul_eq_zero.mp (show tripleP E x * tripleP E x=0 by simpa [pow_two] using hsq) with h|h <;> exact h
  obtain ⟨y,hy⟩ := exists_affine_point E x
  have hd : doubleDen E x≠0 := by
    intro hd0
    have hh := tripleP_relation E x
    rw [hp,hd0,mul_zero,zero_sub] at hh
    exact double_denominator_not_common_zero hy hd0 (neg_eq_zero.mp hh.symm)
  have hq : tripleQ E x≠0 := by
    intro hq0
    have hh := tripleQ_identity E x
    rw [hp,hq0,mul_zero,zero_add] at hh
    exact (pow_ne_zero 2 hd) hh
  rw [eval_phi_three,hp,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_sub,neg_ne_zero]
  exact mul_ne_zero hq hd

theorem sum_x_coords {E : WeierstrassCurve K} {x y u v : K}
    (h₁ : E.toAffine.Nonsingular x y) (h₂ : E.toAffine.Nonsingular u v) (hn : x≠u) :
    ((Point.some x y h₁ + Point.some u v h₂).xRep 0) +
    ((Point.some x y h₁ - Point.some u v h₂).xRep 0) =
      (2*x*u*(x+u)+E.b₂*x*u+E.b₄*(x+u)+E.b₆)/(x-u)^2 := by
  classical
  rw [Point.xRep_add_of_X_ne h₁ h₂ hn,Point.xRep_sub_of_X_ne h₁ h₂ hn]
  simp only [Matrix.cons_val_zero]
  rw [←add_div]
  apply congrArg (fun t : K => t/(x-u)^2)
  have hX := (WeierstrassCurve.Affine.equation_iff x y).mp h₁.1
  have hU := (WeierstrassCurve.Affine.equation_iff u v).mp h₂.1
  rw [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
  linear_combination 2*hX+2*hU

theorem triple_coordinate (E : WeierstrassCurve K) [E.IsElliptic]
    (x y : K) (h : E.toAffine.Nonsingular x y) (hsq : (E.ΨSq 3).eval x≠0) :
    ((3:ℕ) • Point.some x y h).xRep =
      ![(E.Φ 3).eval x / (E.ΨSq 3).eval x,1] := by
  classical
  have hp : tripleP E x≠0 := by
    intro hp0
    exact hsq (by rw [eval_sq_three,hp0]; norm_num)
  let P : E.toAffine.Point := Point.some x y h
  change ((3:ℕ) • P).xRep = _
  by_cases hd : doubleDen E x = 0
  · have hy : (2*y+E.a₁*x+E.a₃)^2=0 := (doubleDen_eq_square h.1).trans hd
    have hy0 : 2*y+E.a₁*x+E.a₃=0 := by
      rcases mul_eq_zero.mp (show (2*y+E.a₁*x+E.a₃)*(2*y+E.a₁*x+E.a₃)=0 by simpa [pow_two] using hy) with h'|h' <;> exact h'
    have hyeq : y=E.toAffine.negY x y := by
      rw [WeierstrassCurve.Affine.negY]
      linear_combination hy0
    have h2 : (2:ℕ) • P=0 := by
      rw [two_nsmul]
      exact Point.add_self_of_Y_eq hyeq
    have h3 : (3:ℕ) • P=P := by
      rw [show (3:ℕ)=2+1 by decide,add_nsmul,h2,one_nsmul,zero_add]
    rw [h3,eval_phi_three,eval_sq_three,hd,mul_zero,sub_zero]
    have hh : x*(tripleP E x)^2/(tripleP E x)^2=x :=
      (div_eq_iff (pow_ne_zero 2 hp)).mpr rfl
    rw [hh]
    rfl
  · have hyne : y≠E.toAffine.negY x y := by
      intro he
      apply hd
      rw [WeierstrassCurve.Affine.negY] at he
      have hv : 2*y+E.a₁*x+E.a₃=0 := by linear_combination he
      rw [←doubleDen_eq_square h.1,hv]
      norm_num
    have hRep2 : ((2:ℕ) • P).xRep = ![doubleNum E x/doubleDen E x,1] := by
      rw [two_nsmul]
      exact Point.xRep_add_self_of_Y_ne h hyne
    cases hQ : (2:ℕ) • P with
    | zero =>
      rw [hQ] at hRep2
      have hh := congrArg (fun v : Fin 2 → K => v 1) hRep2
      simp [Point.xRep] at hh
    | some u v hU =>
      have hXu : u = doubleNum E x/doubleDen E x := by
        rw [hQ,Point.xRep_some] at hRep2
        simpa using congrArg (fun v : Fin 2 → K => v 0) hRep2
      have hdiff : x-u=tripleP E x/doubleDen E x := by
        rw [hXu,tripleP_relation]
        field_simp [hd]
      have hxd : x≠u := by
        intro he
        exact (div_ne_zero hp hd) (hdiff.symm.trans (sub_eq_zero.mpr he))
      have hsub : P-Point.some u v hU = -P := by
        rw [←hQ,two_nsmul]
        abel
      have hadd : P+Point.some u v hU = (3:ℕ) • P := by
        rw [←hQ,show (3:ℕ)=1+2 by decide,add_nsmul,one_nsmul]
      have hsum := sum_x_coords h hU hxd
      change (P+Point.some u v hU).xRep 0+(P-Point.some u v hU).xRep 0=_ at hsum
      rw [hadd,hsub,Point.xRep_neg] at hsum
      change ((3:ℕ) • P).xRep 0+x=_ at hsum
      have hFrac : (2*x*u*(x+u)+E.b₂*x*u+E.b₄*(x+u)+E.b₆)/(x-u)^2 =
          tripleS E x/(tripleP E x)^2 := by
        rw [hdiff,hXu]
        unfold tripleS
        field_simp [hp,hd] <;> ring
      rw [hFrac,triple_sum_identity] at hsum
      have hcalc : (2*x*(tripleP E x)^2-tripleQ E x*doubleDen E x)/(tripleP E x)^2-x =
          (E.Φ 3).eval x/(E.ΨSq 3).eval x := by
        rw [eval_phi_three,eval_sq_three]
        field_simp [hp] <;> ring
      have h0 : ((3:ℕ) • P).xRep 0 = (E.Φ 3).eval x/(E.ΨSq 3).eval x :=
        (eq_sub_of_add_eq hsum).trans hcalc
      have h1 : ((3:ℕ) • P).xRep 1=1 := by
        have hh := Point.xRep_add_of_X_ne h hU hxd
        change (P+Point.some u v hU).xRep=_ at hh
        rw [hadd] at hh
        simpa using congrArg (fun v : Fin 2 → K => v 1) hh
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1

theorem three_divisible (E : WeierstrassCurve K) [E.IsElliptic]
    (P : E.toAffine.Point) : ∃ Q : E.toAffine.Point, (3:ℕ) • Q = P :=
  n_divisible_of_x_coordinate E 3 (by decide) (triple_sep E) (triple_coordinate E) P

theorem three_pow_divisible (E : WeierstrassCurve K) [E.IsElliptic]
    (k : ℕ) (P : E.toAffine.Point) : ∃ Q : E.toAffine.Point, (3^k : ℕ) • Q = P := by
  induction k generalizing P with
  | zero => exact ⟨P,by simp⟩
  | succ k ih =>
    obtain ⟨R,hR⟩ := three_divisible E P
    obtain ⟨Q,hQ⟩ := ih R
    exact ⟨Q,by rw [pow_succ',mul_smul,hQ,hR]⟩

theorem two_three_pow_divisible (E : WeierstrassCurve K) [E.IsElliptic] (a b : ℕ)
    (P : E.toAffine.Point) : ∃ Q : E.toAffine.Point, (2^a*3^b : ℕ) • Q = P := by
  obtain ⟨R,hR⟩ := two_pow_divisible E a P
  obtain ⟨Q,hQ⟩ := three_pow_divisible E b R
  exact ⟨Q,by rw [mul_smul,hQ,hR]⟩

open ATK.BSDRefinada
theorem pontosBar_two_three_pow_divisible (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a b : ℕ) (P : PontosBar E ℚ) : ∃ Q : PontosBar E ℚ, (2^a*3^b : ℕ) • Q = P := by
  letI : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  exact two_three_pow_divisible (E.baseChange (AlgebraicClosure ℚ)) a b P

theorem sha_two_three_pow_lift (E : WeierstrassCurve ℚ) [E.IsElliptic] (a b : ℕ)
    (x : sha E) (hx : (2^a*3^b : ℕ) • x = 0) :
    ∃ g : cociclos E, g ∈ shaZ E ∧
      (∀ σ, (2^a*3^b : ℕ) • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) ∧
      QuotientAddGroup.mk' (cobordos E) g = x.val :=
  ATK.BSDEllipticSelmerLocalLift.sha_n_lifts_to_local_elliptic_cocycle E (2^a*3^b)
    (pontosBar_two_three_pow_divisible E a b) x hx

#print axioms n_divisible_of_x_coordinate
#print axioms eval_den
#print axioms eval_psi_three
#print axioms eval_pre_four
#print axioms eval_sq_three
#print axioms eval_phi_three
#print axioms tripleP_relation
#print axioms tripleQ_identity
#print axioms triple_sum_identity
#print axioms triple_sep
#print axioms sum_x_coords
#print axioms triple_coordinate
#print axioms three_divisible
#print axioms three_pow_divisible
#print axioms two_three_pow_divisible
#print axioms pontosBar_two_three_pow_divisible
#print axioms sha_two_three_pow_lift
end ATK.BSDEllipticThreeDivisible

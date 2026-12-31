import ATK.BSDEllipticDivisionPolynomialRoot20261230
import ATK.BSDEllipticSelmerLocalLift20261230
import Mathlib.Tactic.LinearCombination
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace ATK.BSDEllipticTwoDivisible
open ATK.BSDEllipticDivisionPolynomialRoot
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

def doubleDen (E : WeierstrassCurve K) (z : K) : K :=
  4*z^3 + E.b₂*z^2 + 2*E.b₄*z + E.b₆

def doubleNum (E : WeierstrassCurve K) (z : K) : K :=
  z^4 - E.b₄*z^2 - 2*E.b₆*z - E.b₈

theorem doubleDen_eq_square {E : WeierstrassCurve K} {z y : K}
    (h : E.toAffine.Equation z y) :
    (2*y+E.a₁*z+E.a₃)^2 = doubleDen E z := by
  have he := (WeierstrassCurve.Affine.equation_iff z y).mp h
  unfold doubleDen
  rw [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
  linear_combination 4*he

theorem double_denominator_not_common_zero {E : WeierstrassCurve K} {z y : K}
    (h : E.toAffine.Nonsingular z y) (hd : doubleDen E z = 0) : doubleNum E z ≠ 0 := by
  intro hn
  have hs : (6*z^2+E.b₂*z+E.b₄)^2=0 := by
    unfold doubleDen at hd
    unfold doubleNum at hn
    linear_combination 4*hn+(8*z+E.b₂)*hd+E.b_relation
  have hs0 : 6*z^2+E.b₂*z+E.b₄=0 := by
    rcases mul_eq_zero.mp (show (6*z^2+E.b₂*z+E.b₄)*(6*z^2+E.b₂*z+E.b₄)=0 by simpa [pow_two] using hs) with h'|h' <;> exact h'
  have hy : (2*y+E.a₁*z+E.a₃)^2=0 := (doubleDen_eq_square h.1).trans hd
  have hy0 : 2*y+E.a₁*z+E.a₃=0 := by
    rcases mul_eq_zero.mp (show (2*y+E.a₁*z+E.a₃)*(2*y+E.a₁*z+E.a₃)=0 by simpa [pow_two] using hy) with h'|h' <;> exact h'
  have hx : (2:K)*(E.a₁*y-(3*z^2+2*E.a₂*z+E.a₄))=0 := by
    rw [WeierstrassCurve.b₂,WeierstrassCurve.b₄] at hs0
    linear_combination -hs0+E.a₁*hy0
  have hx0 := (mul_eq_zero.mp hx).resolve_left (by norm_num)
  rcases ((WeierstrassCurve.Affine.nonsingular_iff' z y).mp h).2 with h'|h'
  · exact h' hx0
  · exact h' hy0

theorem exists_affine_point (E : WeierstrassCurve K) [E.IsElliptic] (z : K) :
    ∃ y, E.toAffine.Nonsingular z y := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (doubleDen E z) (n:=2) (by norm_num)
  let y : K := (v-E.a₁*z-E.a₃)/2
  have hy : 2*y+E.a₁*z+E.a₃=v := by
    dsimp [y]
    field_simp <;> ring
  have hs : (2*y+E.a₁*z+E.a₃)^2=doubleDen E z := by rw [hy,hv]
  have he : E.toAffine.Equation z y := by
    apply (WeierstrassCurve.Affine.equation_iff z y).mpr
    apply sub_eq_zero.mp
    have hh : (4:K)*(y^2+E.a₁*z*y+E.a₃*y-(z^3+E.a₂*z^2+E.a₄*z+E.a₆))=0 := by
      unfold doubleDen at hs
      rw [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆] at hs
      linear_combination hs
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  exact ⟨y,WeierstrassCurve.Affine.equation_iff_nonsingular.mp he⟩

theorem two_divisible (E : WeierstrassCurve K) [E.IsElliptic]
    (P : E.toAffine.Point) : ∃ Q : E.toAffine.Point, 2 • Q = P := by
  classical
  cases P with
  | zero => exact ⟨0,by change (2:ℕ) • (0 : E.toAffine.Point) = 0; simp⟩
  | some x y h =>
    obtain ⟨z,hz⟩ := division_equation_has_root E 2 (by norm_num) x
    have hr : doubleNum E z - x*doubleDen E z = 0 := by
      simpa only [Polynomial.IsRoot.def, E.Φ_two,E.ΨSq_two,WeierstrassCurve.Ψ₂Sq,
        Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
        Polynomial.eval_X,Polynomial.eval_add,doubleNum,doubleDen] using hz
    obtain ⟨w,hw⟩ := exists_affine_point E z
    have hd : doubleDen E z ≠ 0 := by
      intro h0
      exact double_denominator_not_common_zero hw h0 (by simpa [h0] using hr)
    have hyne : w ≠ E.toAffine.negY z w := by
      intro he
      apply hd
      rw [WeierstrassCurve.Affine.negY] at he
      have hv : 2*w+E.a₁*z+E.a₃=0 := by linear_combination he
      rw [←doubleDen_eq_square hw.1,hv]
      norm_num
    let Q : E.toAffine.Point := Point.some z w hw
    have hratio : doubleNum E z / doubleDen E z = x := (div_eq_iff hd).mpr (sub_eq_zero.mp hr)
    have hrep : (2 • Q).xRep = (Point.some x y h).xRep := by
      rw [two_nsmul]
      calc
        (Q+Q).xRep = ![doubleNum E z / doubleDen E z,1] := Point.xRep_add_self_of_Y_ne hw hyne
        _ = (Point.some x y h).xRep := by rw [hratio,Point.xRep_some]
    rcases Point.xRep_eq_xRep_iff.mp hrep with h'|h'
    · exact ⟨Q,h'⟩
    · exact ⟨-Q,by rw [smul_neg,h',neg_neg]⟩

theorem two_pow_divisible (E : WeierstrassCurve K) [E.IsElliptic]
    (k : ℕ) (P : E.toAffine.Point) : ∃ Q : E.toAffine.Point, (2^k : ℕ) • Q = P := by
  induction k generalizing P with
  | zero => exact ⟨P,by simp⟩
  | succ k ih =>
    obtain ⟨R,hR⟩ := two_divisible E P
    obtain ⟨Q,hQ⟩ := ih R
    exact ⟨Q,by rw [pow_succ',mul_smul,hQ,hR]⟩

open ATK.BSDRefinada

theorem pontosBar_two_pow_divisible (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (k : ℕ) (P : PontosBar E ℚ) : ∃ Q : PontosBar E ℚ, (2^k : ℕ) • Q = P :=
  by
    letI : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
      unfold WeierstrassCurve.baseChange
      infer_instance
    exact two_pow_divisible (E.baseChange (AlgebraicClosure ℚ)) k P

/-- Actual 2-primary Sha classes have locally trivial torsion cocycles,
with the geometric division premise discharged by the quartic calculation. -/
theorem sha_two_pow_lift (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (k : ℕ) (a : sha E) (ha : (2^k : ℕ) • a = 0) :
    ∃ g : cociclos E, g ∈ shaZ E ∧
      (∀ σ, (2^k : ℕ) • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) ∧
      QuotientAddGroup.mk' (cobordos E) g = a.val :=
  ATK.BSDEllipticSelmerLocalLift.sha_n_lifts_to_local_elliptic_cocycle E (2^k)
    (pontosBar_two_pow_divisible E k) a ha

#print axioms doubleDen_eq_square
#print axioms double_denominator_not_common_zero
#print axioms exists_affine_point
#print axioms two_divisible
#print axioms two_pow_divisible
#print axioms pontosBar_two_pow_divisible
#print axioms sha_two_pow_lift
end ATK.BSDEllipticTwoDivisible

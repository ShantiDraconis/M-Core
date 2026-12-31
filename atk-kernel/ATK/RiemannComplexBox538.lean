import ATK.RiemannCauchySecant538
open Complex
namespace ATK.RiemannComplexBox538

structure Box where
  reLo : ℝ
  reHi : ℝ
  imLo : ℝ
  imHi : ℝ

def Box.contains (B : Box) (z : ℂ) : Prop := B.reLo ≤ z.re ∧ z.re ≤ B.reHi ∧ B.imLo ≤ z.im ∧ z.im ≤ B.imHi
noncomputable def Box.upperRe (B : Box) : ℝ := max |B.reLo| |B.reHi|
noncomputable def Box.upperIm (B : Box) : ℝ := max |B.imLo| |B.imHi|
noncomputable def Box.lowerRe (B : Box) : ℝ := max 0 (max B.reLo (-B.reHi))
noncomputable def Box.lowerIm (B : Box) : ℝ := max 0 (max B.imLo (-B.imHi))

/-- The Euclidean norm enclosure is certified from rectangular coordinates. -/
theorem Box.norm_upper (B : Box) {z : ℂ} {U : ℝ} (hz : B.contains z) (hU : 0 ≤ U)
    (h : B.upperRe^2+B.upperIm^2 ≤ U^2) : ‖z‖ ≤ U := by
  have h1 : |z.re| ≤ B.upperRe := by
    unfold Box.upperRe
    apply abs_le.mpr
    constructor
    · linarith [hz.1, neg_abs_le B.reLo, le_max_left |B.reLo| |B.reHi|]
    · exact hz.2.1.trans ((le_abs_self B.reHi).trans (le_max_right _ _))
  have h2 : |z.im| ≤ B.upperIm := by
    unfold Box.upperIm
    apply abs_le.mpr
    constructor
    · linarith [hz.2.2.1, neg_abs_le B.imLo, le_max_left |B.imLo| |B.imHi|]
    · exact hz.2.2.2.trans ((le_abs_self B.imHi).trans (le_max_right _ _))
  have hs1 : z.re^2 ≤ B.upperRe^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (abs_nonneg z.re) ((abs_nonneg z.re).trans h1))
    rw [← sq_abs z.re]; nlinarith
  have hs2 : z.im^2 ≤ B.upperIm^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (abs_nonneg z.im) ((abs_nonneg z.im).trans h2))
    rw [← sq_abs z.im]; nlinarith
  have hn : ‖z‖^2 ≤ U^2 := by rw [Complex.sq_norm, normSq_apply]; nlinarith
  nlinarith [norm_nonneg z]

/-- Lower norm bounds use only guaranteed magnitude of each coordinate. -/
theorem Box.norm_lower (B : Box) {z : ℂ} {L : ℝ} (hz : B.contains z) (hL : 0 ≤ L)
    (h : L^2 ≤ B.lowerRe^2+B.lowerIm^2) : L ≤ ‖z‖ := by
  have h1 : B.lowerRe ≤ |z.re| := by
    unfold Box.lowerRe
    exact max_le (abs_nonneg _) (max_le (hz.1.trans (le_abs_self _)) (by linarith [hz.2.1, neg_abs_le z.re]))
  have h2 : B.lowerIm ≤ |z.im| := by
    unfold Box.lowerIm
    exact max_le (abs_nonneg _) (max_le (hz.2.2.1.trans (le_abs_self _)) (by linarith [hz.2.2.2, neg_abs_le z.im]))
  have hs1 : B.lowerRe^2 ≤ z.re^2 := by
    have h0 : 0 ≤ B.lowerRe := le_max_left _ _
    have hh := mul_nonneg (sub_nonneg.mpr h1) (add_nonneg h0 (abs_nonneg z.re))
    rw [← sq_abs z.re]; nlinarith
  have hs2 : B.lowerIm^2 ≤ z.im^2 := by
    have h0 : 0 ≤ B.lowerIm := le_max_left _ _
    have hh := mul_nonneg (sub_nonneg.mpr h2) (add_nonneg h0 (abs_nonneg z.im))
    rw [← sq_abs z.im]; nlinarith
  have hn : L^2 ≤ ‖z‖^2 := by rw [Complex.sq_norm, normSq_apply]; nlinarith
  nlinarith [norm_nonneg z]

/-- Difference of two independent complex boxes divided by a positive real. -/
noncomputable def Box.diffDiv (B C : Box) (h : ℝ) : Box :=
  ⟨(B.reLo-C.reHi)/h, (B.reHi-C.reLo)/h, (B.imLo-C.imHi)/h, (B.imHi-C.imLo)/h⟩

theorem Box.diffDiv_contains (B C : Box) {z w : ℂ} {h : ℝ} (hh : 0 < h)
    (hz : B.contains z) (hw : C.contains w) : (B.diffDiv C h).contains ((z-w)/(h:ℂ)) := by
  have hre : ((z-w)/(h:ℂ)).re = (z.re-w.re)/h := by
    simp [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.sub_re]
  have him : ((z-w)/(h:ℂ)).im = (z.im-w.im)/h := by
    simp [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.sub_im]
  simp only [Box.contains, Box.diffDiv, hre, him]
  refine ⟨?_,?_,?_,?_⟩ <;> apply (div_le_div_iff_of_pos_right hh).mpr <;>
    linarith [hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]

end ATK.RiemannComplexBox538
#print axioms ATK.RiemannComplexBox538.Box.norm_upper
#print axioms ATK.RiemannComplexBox538.Box.norm_lower
#print axioms ATK.RiemannComplexBox538.Box.diffDiv_contains

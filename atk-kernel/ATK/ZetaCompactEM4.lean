import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Analytic remainder bound and geometric exclusion transport.
The exact EM4 expansion identity is a separate classical input, not an axiom
or a claimed Lean proof of the full numerical cover. -/
namespace ATK.ZetaCompactEM4
open Complex Set MeasureTheory

noncomputable def B4 (x : ℝ) : ℝ :=
  (Int.fract x)^2*(1-Int.fract x)^2-1/30

theorem B4_abs_le (x : ℝ) : |B4 x|≤1/30 := by
  have hx := Int.fract_nonneg x
  have hx1 := (Int.fract_lt_one x).le
  have hp : 0 ≤ Int.fract x*(1-Int.fract x) := mul_nonneg hx (sub_nonneg.mpr hx1)
  have hq : Int.fract x*(1-Int.fract x) ≤ 1/4 := by nlinarith [sq_nonneg (Int.fract x-1/2)]
  have hs : (Int.fract x*(1-Int.fract x))^2≤(1/4:ℝ)^2 := by
    exact pow_le_pow_left₀ hp hq 2
  unfold B4
  rw [←mul_pow,abs_le]
  constructor <;> nlinarith [sq_nonneg (Int.fract x*(1-Int.fract x))]

noncomputable def remainderIntegral (s : ℂ) : ℂ :=
  ∫ t in Ioi (32:ℝ), (t:ℂ)^(-s-4)*(B4 t:ℂ)

theorem remainder_integral_norm (s : ℂ) (hs : 1/2≤s.re) :
    ‖remainderIntegral s‖≤ (32:ℝ)^(-s.re-3)/(30*(s.re+3)) := by
  unfold remainderIntegral
  have hi : IntegrableOn (fun t:ℝ => (1/30:ℝ)*t^(-s.re-4)) (Ioi (32:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0:ℝ)<32)).const_mul _
  refine (MeasureTheory.norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0<t := lt_trans (by norm_num : (0:ℝ)<32) ht
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0,Complex.norm_real,Real.norm_eq_abs]
    change t^(-s.re-4)*|B4 t| ≤ (1/30:ℝ)*t^(-s.re-4)
    calc _ ≤ t^(-s.re-4)*(1/30:ℝ) := mul_le_mul_of_nonneg_left (B4_abs_le t) (Real.rpow_nonneg ht0.le _)
         _ = _ := mul_comm _ _
  · rw [MeasureTheory.integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) (by norm_num : (0:ℝ)<32),
      show -s.re-4+1 = -s.re-3 by ring]
    have hn : -3-s.re ≠ 0 := by linarith
    have hn2 : -s.re-3 ≠ 0 := by linarith
    have hp : s.re+3 ≠ 0 := by linarith
    field_simp [hn,hn2,hp]
    <;> ring

noncomputable def p4 (s : ℂ) : ℂ := s*(s+1)*(s+2)*(s+3)

theorem p4_bound (s : ℂ) (hs : 1/2≤s.re) (hS:s.re≤1) (ht:|s.im|≤15) :
    ‖p4 s‖≤16*17*18*19 := by
  have h0 : ‖s‖≤16 := (Complex.norm_le_abs_re_add_abs_im s).trans (by rw [abs_of_nonneg (by linarith : 0≤s.re)]; linarith)
  have h1 : ‖s+1‖≤17 := (norm_add_le _ _).trans (by simp; linarith)
  have h2 : ‖s+2‖≤18 := (norm_add_le _ _).trans (by norm_num; linarith)
  have h3 : ‖s+3‖≤19 := (norm_add_le _ _).trans (by norm_num; linarith)
  unfold p4
  rw [norm_mul,norm_mul,norm_mul]
  gcongr

theorem decay32 (sigma : ℝ) (hs : 1/2≤sigma) :
    (32:ℝ)^(-sigma-3)≤1/(4*32^3) := by
  calc
    _ ≤ (32:ℝ)^(-(1/2:ℝ)-3) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = ((32:ℝ)^(-(1/2:ℝ)))*((32:ℝ)^(-3:ℝ)) := Real.rpow_add (by norm_num) _ _
    _ ≤ (1/4:ℝ)*((32:ℝ)^(-3:ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [Real.rpow_neg (by norm_num : 0≤(32:ℝ)),← Real.sqrt_eq_rpow]
      have hr : (4:ℝ)≤Real.sqrt 32 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      simpa only [one_div] using (inv_le_inv₀ (by norm_num) (by positivity)).mpr hr
    _ = _ := by norm_num [Real.rpow_neg, Real.rpow_natCast]

noncomputable def rem4 (s : ℂ) : ℂ := (p4 s/24)*remainderIntegral s

theorem rem4_uniform (s : ℂ) (hs : 1/2≤s.re) (hS:s.re≤1) (ht:|s.im|≤15) :
    ‖rem4 s‖≤323/983040 := by
  have hD := decay32 s.re hs
  have hI := remainder_integral_norm s hs
  have hP := p4_bound s hs hS ht
  have hI0 : ‖remainderIntegral s‖ ≤ (1/(4*32^3:ℝ))/(30*3) := by
    exact hI.trans (div_le_div₀ (by positivity) hD (by norm_num) (by linarith))
  unfold rem4
  rw [norm_mul,norm_div]
  have he : ‖(24:ℂ)‖=(24:ℝ) := by norm_num
  rw [he]
  calc _ ≤ (16*17*18*19/24:ℝ)*((1/(4*32^3:ℝ))/(30*3)) := by gcongr
       _ = _ := by norm_num

/-- Exact finite approximation matching the Python Euler–Maclaurin evaluator. -/
noncomputable def em4 (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range 31, ((n:ℂ)+1)^(-s))+
  (32:ℂ)^(-s)*32/(s-1)+(32:ℂ)^(-s)/2+
  (32:ℂ)^(-s)*s/(12*32)-
  (32:ℂ)^(-s)*s*(s+1)*(s+2)/(720*32^3)

theorem abs_coordinate_error (z w : ℂ) (E : ℝ) (h : ‖z-w‖≤E) :
    |z.re-w.re|≤E ∧ |z.im-w.im|≤E := by
  exact ⟨(Complex.abs_re_le_norm (z-w)).trans h,(Complex.abs_im_le_norm (z-w)).trans h⟩

theorem norm_lower_from_re (z : ℂ) (l u δ : ℝ)
    (hl : l≤z.re) (hu : z.re≤u) (hm : δ≤l ∨ δ≤ -u) :
    δ≤‖z‖ := by
  rcases hm with hm|hm
  · exact hm.trans (hl.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  · exact hm.trans ((neg_le_neg hu).trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _)))

theorem norm_lower_from_im (z : ℂ) (l u δ : ℝ)
    (hl : l≤z.im) (hu : z.im≤u) (hm : δ≤l ∨ δ≤ -u) :
    δ≤‖z‖ := by
  rcases hm with hm|hm
  · exact hm.trans (hl.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _)))
  · exact hm.trans ((neg_le_neg hu).trans ((neg_le_abs _).trans (Complex.abs_im_le_norm _)))

/-- Certified propagation once the classical EM4 identity and an enclosure of
the finite expression are furnished. No new axiom for that identity. -/
theorem em4_error_of_identity (s : ℂ) (hs : 1/2≤s.re) (hS:s.re≤1) (ht:|s.im|≤15)
    (hid : riemannZeta s-em4 s= -rem4 s) :
    ‖riemannZeta s-em4 s‖≤323/983040 := by
  rw [hid,norm_neg]
  exact rem4_uniform s hs hS ht

theorem lower_bound_excludes_zero (s : ℂ) (δ : ℝ) (hδ:0<δ) (h : δ≤‖riemannZeta s‖) :
    riemannZeta s≠0 := by
  intro hz
  rw [hz,norm_zero] at h
  linarith

#print axioms B4_abs_le
#print axioms remainder_integral_norm
#print axioms p4_bound
#print axioms decay32
#print axioms rem4_uniform
#print axioms abs_coordinate_error
#print axioms norm_lower_from_re
#print axioms norm_lower_from_im
#print axioms em4_error_of_identity
#print axioms lower_bound_excludes_zero
end ATK.ZetaCompactEM4

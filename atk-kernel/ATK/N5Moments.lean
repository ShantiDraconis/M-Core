import ATK.N5ExactThermalAdapter
import ATK.XiMomentos

open Complex Real MeasureTheory Set Filter Topology
noncomputable section
namespace ATK.N5Moments
open ATK.DBN ATK.DBNF ATK.XiCresc ATK.N5SubquadraticGrowth

def coeff (s : ℝ) (n : ℕ) : ℝ :=
    (∫ u in Ioi (0:ℝ), peso s u * u^(2*n)) / (2*n).factorial

def K (s y : ℝ) : ℝ := 160*Real.exp (s^2+2/3*(2*y)*Real.sqrt (2*y))

theorem pointwise (s : ℝ) {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) (n : ℕ) :
    |peso s u| *((y*u)^(2*n)/((2*n).factorial:ℝ)) ≤
      (1/4:ℝ)^n*(K s y)*Real.exp (-u) := by
  have h := Real.pow_div_factorial_le_exp (2*y*u) (by positivity) (2*n)
  have he : (y*u)^(2*n) = (1/4:ℝ)^n*(2*y*u)^(2*n) := by
    rw [show 2*y*u = 2*(y*u) by ring,mul_pow (2:ℝ) (y*u),pow_mul (2:ℝ),show (2:ℝ)^2 = 4 by norm_num,← mul_assoc,← mul_pow]
    norm_num
  rw [he,mul_div_assoc]
  have hw := weight_bound ATK.XiPhi.Phi (fun u hu => Phi_cota hu) (t:=s) (y:=2*y) hu (by positivity)
  change |peso s u| * Real.exp (2*y*u) ≤ K s y * Real.exp (-u) at hw
  calc
    _ ≤ |peso s u| *((1/4:ℝ)^n*Real.exp (2*y*u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (abs_nonneg _)
    _ = (1/4:ℝ)^n*(|peso s u| *Real.exp (2*y*u)) := by ring
    _ ≤ (1/4:ℝ)^n*(K s y*Real.exp (-u)) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

theorem integrable_moment (s : ℝ) (n : ℕ) :
    IntegrableOn (fun u : ℝ => peso s u*u^(2*n)) (Ioi 0) := by
  let C : ℝ := ((2*n).factorial:ℝ)*(1/4:ℝ)^n*K s 1
  refine Integrable.mono' (ATK.XiPhi.integrableOn_exp_neg_mul C) ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    have hp : ContinuousOn (peso s) (Ici 0) :=
      (by fun_prop : Continuous fun u : ℝ => Real.exp (s*u^2)).continuousOn.mul continuousOn_Phi
    exact (hp.mono Ioi_subset_Ici_self).mul (by fun_prop)
  · apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu
    have h := pointwise s (le_of_lt hu) (show 0 ≤ (1:ℝ) by norm_num) n
    simp only [one_mul] at h
    have hf : 0 < ((2*n).factorial:ℝ) := by positivity
    have hu' : 0 ≤ u^(2*n) := pow_nonneg (le_of_lt hu) _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hu']
    unfold C
    have hh := mul_le_mul_of_nonneg_right h hf.le
    rw [mul_assoc,div_mul_cancel₀ _ hf.ne'] at hh
    calc
      _ ≤ _ := hh.trans (le_of_eq (by ring))

theorem int_abs_le (s : ℝ) (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∫ u in Ioi (0:ℝ), |peso s u| *((y*u)^(2*n)/((2*n).factorial:ℝ)) ≤
      (1/4:ℝ)^n*K s y := by
  calc
    _ ≤ ∫ u in Ioi (0:ℝ), (1/4:ℝ)^n*K s y*Real.exp (-u) := by
      refine integral_mono_of_nonneg ?_ (ATK.XiPhi.integrableOn_exp_neg_mul _) ?_
      · exact Eventually.of_forall fun u => mul_nonneg (abs_nonneg _) (div_nonneg (by rw [pow_mul]; positivity) (by positivity))
      · exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => pointwise s (le_of_lt hu) hy n
    _ = _ := by rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

theorem coeff_pos (s : ℝ) (n : ℕ) : 0 < coeff s n := by
  unfold coeff
  apply div_pos _ (by positivity)
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (integrable_moment s n)]
  · have hs : Ioi (0:ℝ) ⊆ Function.support (fun u => peso s u*u^(2*n)) ∩ Ioi 0 :=
      fun u hu => ⟨(mul_pos (peso_pos s (le_of_lt hu)) (pow_pos hu _)).ne',hu⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hs)
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
      (mul_pos (peso_pos s (le_of_lt hu)) (pow_pos hu _)).le


theorem hasSum_H (s : ℝ) (z : ℂ) :
    HasSum (fun n => (coeff s n : ℂ) * (-z^2)^n) (H s z) := by
  set F : ℕ → ℝ → ℂ := fun n u =>
    (peso s u : ℂ) * ((-1)^n*(z*u)^(2*n)/((2*n).factorial:ℂ)) with hF
  have hFn : ∀ n u, F n u =
      ((-1)^n*z^(2*n)/((2*n).factorial:ℂ))*((peso s u*u^(2*n):ℝ):ℂ) := by
    intro n u
    simp only [hF]
    push_cast
    ring
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    have h := (Integrable.ofReal (𝕜 := ℂ) (integrable_moment s n)).const_mul
      ((-1)^n*z^(2*n)/((2*n).factorial:ℂ))
    exact h.congr (Eventually.of_forall fun u => (hFn n u).symm)
  have hnorm : ∀ n u, 0 ≤ u → ‖F n u‖ =
      |peso s u| * ((‖z‖*u)^(2*n)/((2*n).factorial:ℝ)) := by
    intro n u hu
    simp only [hF,norm_mul,norm_div,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,abs_of_nonneg hu]
  have hsum : Summable fun n => ∫ u in Ioi (0:ℝ), ‖F n u‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun u => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num) :
        Summable fun n : ℕ => (1/4:ℝ)^n).mul_right (K s ‖z‖))
    calc
      _ = ∫ u in Ioi (0:ℝ), |peso s u| * ((‖z‖*u)^(2*n)/((2*n).factorial:ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu => hnorm n u (le_of_lt hu)
      _ ≤ _ := int_abs_le s n (norm_nonneg z)
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  have htsum : ∀ u, ∑' n, F n u = (peso s u : ℂ)*Complex.cos (z*u) :=
    fun u => ((Complex.hasSum_cos (z*u)).mul_left (peso s u : ℂ)).tsum_eq
  simp only [htsum] at h
  unfold H
  convert h using 1
  funext n
  have hI : (∫ u in Ioi (0:ℝ), F n u) =
      ((-1)^n*z^(2*n)/((2*n).factorial:ℂ))*
      ((∫ u in Ioi (0:ℝ), peso s u*u^(2*n):ℝ):ℂ) := by
    simp only [hFn]
    rw [integral_const_mul,integral_complex_ofReal]
  rw [hI]
  unfold coeff
  push_cast
  rw [neg_pow,pow_mul]
  ring

theorem inteira_coeff (s : ℝ) : ATK.Edrei.Inteira (coeff s) := by
  intro R hR
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hR n)) (fun n => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num) :
        Summable fun n : ℕ => (1/4:ℝ)^n).mul_right (K s (Real.sqrt R)))
  rw [abs_of_pos (coeff_pos s n)]
  have he : coeff s n*R^n =
      ∫ u in Ioi (0:ℝ), |peso s u| * ((Real.sqrt R*u)^(2*n)/((2*n).factorial:ℝ)) := by
    have hpt : ∀ u ∈ Ioi (0:ℝ), |peso s u| * ((Real.sqrt R*u)^(2*n)/((2*n).factorial:ℝ)) =
        peso s u*u^(2*n)*(R^n/(2*n).factorial) := by
      intro u hu
      rw [abs_of_pos (peso_pos s (le_of_lt hu)),mul_pow,pow_mul (Real.sqrt R),Real.sq_sqrt hR]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,integral_mul_const]
    unfold coeff
    ring
  rw [he]
  exact int_abs_le s n (Real.sqrt_nonneg R)

theorem ev_coeff (s : ℝ) (z : ℂ) : ATK.Edrei.ev (coeff s) (-z^2) = H s z :=
  (hasSum_H s z).tsum_eq

end ATK.N5Moments
#print axioms ATK.N5Moments.pointwise
#print axioms ATK.N5Moments.integrable_moment
#print axioms ATK.N5Moments.int_abs_le
#print axioms ATK.N5Moments.coeff_pos

#print axioms ATK.N5Moments.hasSum_H
#print axioms ATK.N5Moments.inteira_coeff
#print axioms ATK.N5Moments.ev_coeff

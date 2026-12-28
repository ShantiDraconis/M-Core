import ATK.N7KernelObstruction
import ATK.N7FourPoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Real Complex MeasureTheory Filter Topology Set
noncomputable section
namespace ATK.N7GaussianLocalization
open ATK.XiPhi ATK.XiCresc ATK.N7KernelObstruction ATK.DBN

def phiEven (u : ℝ) : ℝ := Phi |u|

theorem continuous_phiEven : Continuous phiEven := by
  have h := continuousOn_Phi.comp continuous_abs.continuousOn
    (show Set.MapsTo (fun x : ℝ => |x|) Set.univ (Ici 0) from fun x _ => abs_nonneg x)
  exact continuousOn_univ.mp h

def gaussian (v : ℝ) : ℝ := Real.exp (-v^2)

def sample (n : ℕ) (y : ℝ) : ℝ :=
    ∫ v : ℝ, gaussian v*phiEven (y+v/(n:ℝ))

theorem gaussian_integrable : Integrable gaussian := by
  unfold gaussian
  simpa using (integrable_exp_neg_mul_sq (b:=1) (by norm_num))

theorem gaussian_mass : (∫ v : ℝ, gaussian v) = Real.sqrt Real.pi := by
  simpa [gaussian] using integral_gaussian 1

theorem sample_limit (y : ℝ) :
    Tendsto (fun n : ℕ => sample n y) atTop (𝓝 (phiEven y * Real.sqrt Real.pi)) := by
  have h := tendsto_integral_filter_of_dominated_convergence (l:=(atTop:Filter ℕ))
    (F:=fun n v => gaussian v*phiEven (y+v/(n:ℝ)))
    (f:=fun v => gaussian v*phiEven y) (fun v => 160*gaussian v)
    (Eventually.of_forall fun n => (show Continuous (fun v : ℝ => gaussian v*phiEven (y+v/(n:ℝ))) by
      unfold gaussian
      exact (by fun_prop : Continuous fun v : ℝ => Real.exp (-v^2)).mul (continuous_phiEven.comp (by fun_prop))).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun v => by
      unfold gaussian
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm (160:ℝ)]
      exact mul_le_mul_of_nonneg_left (Phi_bounded (abs_nonneg _)) (Real.exp_pos _).le)
    (gaussian_integrable.const_mul 160) (Eventually.of_forall fun v => by
      have hr : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have harg : Tendsto (fun n : ℕ => y+v/(n:ℝ)) atTop (𝓝 y) := by
        simpa [div_eq_mul_inv] using (hr.const_mul v).const_add y
      exact ((continuous_phiEven.continuousAt.tendsto.comp harg).const_mul (gaussian v)))
  rw [integral_mul_const,gaussian_mass,mul_comm] at h
  exact h

def shifted (n : ℕ) (y u : ℝ) : ℝ :=
    Real.exp (-((n:ℝ)*(u-y))^2)*phiEven u

theorem shifted_integrable (n : ℕ) (hn : 0 < n) (y : ℝ) : Integrable (shifted n y) := by
  have hg := (integrable_exp_neg_mul_sq (b:=(n:ℝ)^2) (by positivity)).comp_sub_right y
  have hG : Integrable (fun u : ℝ => Real.exp (-((n:ℝ)*(u-y))^2)) := by
    convert hg using 1
    funext u
    congr 1
    ring
  refine Integrable.mono' (hG.const_mul 160) ?_ ?_
  · exact ((by fun_prop : Continuous (fun u => Real.exp (-((n:ℝ)*(u-y))^2))).mul continuous_phiEven).aestronglyMeasurable
  · exact Eventually.of_forall fun u => by
      unfold shifted
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm (160:ℝ)]
      exact mul_le_mul_of_nonneg_left (Phi_bounded (abs_nonneg _)) (Real.exp_pos _).le

theorem sample_eq_shifted (n : ℕ) (hn : 0 < n) (y : ℝ) :
    sample n y = (n:ℝ) * ∫ u : ℝ, shifted n y u := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold sample
  have he : (fun v : ℝ => gaussian v*phiEven (y+v/(n:ℝ))) =
      fun v => shifted n y ((v+(n:ℝ)*y)/(n:ℝ)) := by
    funext v
    have hv : (v+(n:ℝ)*y)/(n:ℝ) = y+v/(n:ℝ) := by field_simp; ring
    rw [hv]
    unfold shifted gaussian
    congr 2
    field_simp
    ring
  rw [he,integral_add_right_eq_self (fun v : ℝ => shifted n y (v/(n:ℝ))) ((n:ℝ)*y)]
  rw [MeasureTheory.Measure.integral_comp_div]
  simp [abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity),smul_eq_mul]


open ATK.N7FourPoint

theorem L_cosh (s x : ℝ) :
    L s x = ∫ u in Ioi (0:ℝ), peso s u*Real.cosh (Real.sqrt x*u) := by
  unfold L H
  have he : (fun u : ℝ => (peso s u:ℂ)*Complex.cos ((I*(Real.sqrt x:ℂ))*u)) =
      fun u => ((peso s u*Real.cosh (Real.sqrt x*u):ℝ):ℂ) := by
    funext u
    rw [show (I*(Real.sqrt x:ℂ))*u = ((Real.sqrt x*u:ℝ):ℂ)*I by push_cast;ring,
      Complex.cos_mul_I,← Complex.ofReal_cosh,Complex.ofReal_mul]
  rw [he,integral_complex_ofReal,Complex.ofReal_re]

theorem shifted_pair (n : ℕ) (y u : ℝ) (hu : 0 < u) :
    shifted n y u + shifted n y (-u) =
      (2*Real.exp (-(n:ℝ)^2*y^2))*(peso (-(n:ℝ)^2) u*Real.cosh (2*(n:ℝ)^2*y*u)) := by
  unfold shifted phiEven peso
  rw [abs_of_pos hu,abs_neg,abs_of_pos hu,Real.cosh_eq]
  have ep : -((n:ℝ)*(u-y))^2 =
    -(n:ℝ)^2*y^2 + (-(n:ℝ)^2*u^2) + 2*(n:ℝ)^2*y*u := by ring
  have em : -((n:ℝ)*(-u-y))^2 =
    -(n:ℝ)^2*y^2 + (-(n:ℝ)^2*u^2) + -(2*(n:ℝ)^2*y*u) := by ring
  rw [ep,em]
  simp only [Real.exp_add]
  ring

theorem shifted_eq_L (n : ℕ) (hn : 0 < n) (y : ℝ) (hy : 0 ≤ y) :
    (∫ u : ℝ, shifted n y u) =
      (2*Real.exp (-(n:ℝ)^2*y^2))*L (-(n:ℝ)^2) ((2*(n:ℝ)^2*y)^2) := by
  have hI := shifted_integrable n hn y
  have hIN : IntegrableOn (fun u => shifted n y (-u)) (Ioi 0) :=
    (hI.comp_neg).integrableOn
  rw [← integral_add_compl measurableSet_Ioi hI,compl_Ioi,
    ← integral_comp_neg_Ioi 0 (shifted n y)]
  simp only [neg_zero]
  rw [← integral_add hI.integrableOn hIN]
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => shifted_pair n y u hu]
  rw [integral_const_mul,L_cosh,Real.sqrt_sq (by positivity)]

theorem sample_scaled (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) :
    sample n (Real.sqrt x) =
      (2*(n:ℝ))*Real.exp (-(n:ℝ)^2*x)*L (-(n:ℝ)^2) (4*(n:ℝ)^4*x) := by
  rw [sample_eq_shifted n hn,shifted_eq_L n hn _ (Real.sqrt_nonneg _),Real.sq_sqrt hx]
  have he : (2*(n:ℝ)^2*Real.sqrt x)^2 = 4*(n:ℝ)^4*x := by
    calc
      _ = 4*(n:ℝ)^4*(Real.sqrt x)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hx]
  rw [he]
  ring

end ATK.N7GaussianLocalization
#print axioms ATK.N7GaussianLocalization.continuous_phiEven
#print axioms ATK.N7GaussianLocalization.sample_limit
#print axioms ATK.N7GaussianLocalization.shifted_integrable
#print axioms ATK.N7GaussianLocalization.sample_eq_shifted

#print axioms ATK.N7GaussianLocalization.L_cosh
#print axioms ATK.N7GaussianLocalization.shifted_pair
#print axioms ATK.N7GaussianLocalization.shifted_eq_L
#print axioms ATK.N7GaussianLocalization.sample_scaled

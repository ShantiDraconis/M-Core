import ATK.MellinPlancherel
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set FourierTransform Complex
open scoped BigOperators FourierTransform

namespace MCore.RH.R0
abbrev BaseDomain := ℝ
noncomputable def chiRepresentative (x : BaseDomain) : ℝ :=
  if 0 < x ∧ x < 1 then 1 else 0
noncomputable def rhoBase (t : ℝ) : ℝ := Int.fract t
def rhoIndex (n : ℕ) : ℕ := n + 1
noncomputable def rhoRepresentative (n : ℕ) (x : BaseDomain) : ℝ :=
  rhoBase (1 / (((rhoIndex n : ℕ) : ℝ) * x))
noncomputable def chiRepresentativeC (x : ℝ) : ℂ := (chiRepresentative x : ℂ)
noncomputable def rhoRepresentativeC (n : ℕ) (x : ℝ) : ℂ := (rhoRepresentative n x : ℂ)
noncomputable def complexFiniteCombinationRepresentative {N : ℕ} (c : Fin N → ℝ) (x : ℝ) : ℂ :=
  ∑ i : Fin N, (c i : ℂ) * rhoRepresentativeC i x
noncomputable def residualRepresentativeC {N : ℕ} (c : Fin N → ℝ) (x : ℝ) : ℂ :=
  chiRepresentativeC x - complexFiniteCombinationRepresentative c x

noncomputable def logResidualC {N : ℕ} (c : Fin N → ℝ) (u : ℝ) : ℂ :=
  (Real.exp (-u / 2) : ℂ) * residualRepresentativeC c (Real.exp (-u))

noncomputable def rhoLinearCombinationC {N : ℕ} (c : Fin N → ℝ) (x : ℝ) : ℂ :=
  ∑ i : Fin N, (c i : ℂ) * rhoRepresentativeC i x

noncomputable def residualLogPullback {N : ℕ} (c : Fin N → ℝ) (u : ℝ) : ℂ :=
  Real.exp (-(1 / 2 : ℝ) * u) • residualRepresentativeC c (Real.exp (-u))

theorem logPullback_eq_logResidual {N : ℕ} (c : Fin N → ℝ) :
    residualLogPullback c = logResidualC c := by
  funext u
  have he : -(1 / 2 : ℝ) * u = -u / 2 := by ring
  unfold residualLogPullback logResidualC
  rw [he, Complex.real_smul]

theorem chiC_norm_le_one (x : ℝ) : ‖chiRepresentativeC x‖ ≤ 1 := by
  unfold chiRepresentativeC chiRepresentative
  split <;> simp

theorem chiC_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : chiRepresentativeC x = 0 := by
  simp [chiRepresentativeC, chiRepresentative, not_lt_of_ge hx]

theorem rhoC_norm_le_one (n : ℕ) (x : ℝ) : ‖rhoRepresentativeC n x‖ ≤ 1 := by
  unfold rhoRepresentativeC rhoRepresentative rhoBase
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

theorem rhoC_norm_le_inv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖rhoRepresentativeC n x‖ ≤ 1 / x := by
  unfold rhoRepresentativeC rhoRepresentative rhoBase
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
  have ha : (1 : ℝ) ≤ (rhoIndex n : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hz : 0 ≤ 1 / ((rhoIndex n : ℝ) * x) := by positivity
  have hfloor : (0 : ℝ) ≤ (⌊1 / ((rhoIndex n : ℝ) * x)⌋ : ℤ) := by
    exact_mod_cast Int.floor_nonneg.mpr hz
  calc
    Int.fract (1 / ((rhoIndex n : ℝ) * x)) ≤ 1 / ((rhoIndex n : ℝ) * x) := by
      unfold Int.fract
      linarith
    _ ≤ 1 / x := one_div_le_one_div_of_le hx (by nlinarith)

noncomputable def A {N : ℕ} (c : Fin N → ℝ) : ℝ := 1 + ∑ i : Fin N, |c i|

theorem A_nonneg {N : ℕ} (c : Fin N → ℝ) : 0 ≤ A c := by unfold A; positivity

theorem residualC_near_bound {N : ℕ} (c : Fin N → ℝ) (x : ℝ) :
    ‖residualRepresentativeC c x‖ ≤ A c := by
  unfold residualRepresentativeC complexFiniteCombinationRepresentative A
  calc
    ‖chiRepresentativeC x - ∑ i : Fin N, (c i : ℂ) * rhoRepresentativeC i x‖
        ≤ ‖chiRepresentativeC x‖ + ‖∑ i : Fin N, (c i : ℂ) * rhoRepresentativeC i x‖ := norm_sub_le ..
    _ ≤ 1 + ∑ i : Fin N, ‖(c i : ℂ) * rhoRepresentativeC i x‖ :=
      add_le_add (chiC_norm_le_one x) (norm_sum_le _ _)
    _ ≤ 1 + ∑ i : Fin N, |c i| := by
      gcongr with i
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left (rhoC_norm_le_one i x) (abs_nonneg (c i))

theorem residualC_tail_bound {N : ℕ} (c : Fin N → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ‖residualRepresentativeC c x‖ ≤ A c * (1 / x) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  unfold residualRepresentativeC complexFiniteCombinationRepresentative
  rw [chiC_zero_of_one_le hx, zero_sub, norm_neg]
  calc
    ‖∑ i : Fin N, (c i : ℂ) * rhoRepresentativeC i x‖ ≤
        ∑ i : Fin N, ‖(c i : ℂ) * rhoRepresentativeC i x‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, |c i| * (1 / x) := by
      gcongr with i
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (rhoC_norm_le_inv i hx0) (abs_nonneg (c i))
    _ ≤ A c * (1 / x) := by
      rw [← Finset.sum_mul, A]
      gcongr
      linarith

theorem logResidualC_bound {N : ℕ} (c : Fin N → ℝ) (u : ℝ) :
    ‖logResidualC c u‖ ≤ A c * Real.exp (-|u| / 2) := by
  rw [logResidualC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, mul_comm (A c)]
    exact mul_le_mul_of_nonneg_left (residualC_near_bound c _) (Real.exp_pos _).le
  · rw [abs_of_nonpos hu]
    have hx : 1 ≤ Real.exp (-u) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    calc
      Real.exp (-u / 2) * ‖residualRepresentativeC c (Real.exp (-u))‖
        ≤ Real.exp (-u / 2) * (A c * (1 / Real.exp (-u))) :=
          mul_le_mul_of_nonneg_left (residualC_tail_bound c hx) (Real.exp_pos _).le
      _ = A c * Real.exp (- -u / 2) := by
        rw [one_div, ← Real.exp_neg]
        rw [show - -u = u by ring]
        calc
          Real.exp (-u / 2) * (A c * Real.exp u) = A c * (Real.exp (-u / 2) * Real.exp u) := by ring
          _ = A c * Real.exp (u / 2) := by rw [← Real.exp_add]; congr 2; ring

theorem logResidualC_measurable {N : ℕ} (c : Fin N → ℝ) : Measurable (logResidualC c) := by
  have hchi : Measurable chiRepresentative := by
    unfold chiRepresentative
    exact Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) measurable_const measurable_const
  have hrho (i : ℕ) : Measurable (rhoRepresentative i) := by
    unfold rhoRepresentative rhoBase
    exact (measurable_const.div (measurable_const.mul measurable_id)).fract
  have hres : Measurable (residualRepresentativeC c) := by
    unfold residualRepresentativeC chiRepresentativeC complexFiniteCombinationRepresentative rhoRepresentativeC
    exact hchi.complex_ofReal.sub (Finset.measurable_sum _ fun i _ => measurable_const.mul (hrho i).complex_ofReal)
  unfold logResidualC
  exact (measurable_ofReal.comp ((Real.continuous_exp.comp ((continuous_neg.comp continuous_id).div_const 2)).measurable)).mul
    (hres.comp (Real.continuous_exp.comp continuous_neg).measurable)

theorem integrable_abs_exp (a : ℝ) (ha : 0 < a) :
    Integrable (fun u : ℝ => Real.exp (-a * |u|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic ha 0).congr_fun ?_ measurableSet_Iic
    intro u hu
    change Real.exp (a*u) = Real.exp (-a * |u|)
    rw [abs_of_nonpos (show u ≤ 0 from hu)]
    congr 1
    ring
  · refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun ?_ measurableSet_Ioi
    intro u hu
    change Real.exp (-a*u) = Real.exp (-a * |u|)
    rw [abs_of_pos (show 0 < u from hu)]

theorem logResidualC_integrable {N : ℕ} (c : Fin N → ℝ) : Integrable (logResidualC c) volume := by
  have hd := (integrable_abs_exp (1 / 2) (by norm_num)).const_mul (A c)
  refine hd.mono' (logResidualC_measurable c).aestronglyMeasurable ?_
  filter_upwards with u
  convert logResidualC_bound c u using 1
  congr 2
  ring

theorem logResidualC_memLp_two {N : ℕ} (c : Fin N → ℝ) : MemLp (logResidualC c) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (logResidualC_measurable c).aestronglyMeasurable]
  have hd := (integrable_abs_exp 1 (by norm_num)).const_mul (A c ^ 2)
  refine hd.mono' ((logResidualC_measurable c).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖logResidualC c u‖ ^ 2 ≤ (A c * Real.exp (-|u| / 2)) ^ 2 := by
      gcongr
      exact logResidualC_bound c u
    _ = A c ^ 2 * Real.exp (-1 * |u|) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring

def FourierIntegralLpCompatibility : Prop :=
  ∀ (N : ℕ) (c : Fin N → ℝ),
    ∃ hL2 : MemLp (logResidualC c) 2 volume,
      ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) (hL2.toLp (logResidualC c)) : ℝ → ℂ)
        =ᵐ[volume] fun y : ℝ => 𝓕 (logResidualC c) y

structure ResidualFourierCompatibility {N : ℕ} (c : Fin N → ℝ) where
  memLpOne : MemLp (residualLogPullback c) 1 volume
  memLpTwo : MemLp (residualLogPullback c) 2 volume
  ae_fourier :
    ((𝓕 (memLpTwo.toLp (residualLogPullback c)) : Lp ℂ 2 volume) : ℝ → ℂ)
      =ᵐ[volume] (fun y : ℝ => 𝓕 (residualLogPullback c) y)

theorem fourierIntegralLpCompatibility_proved : FourierIntegralLpCompatibility := by
  intro N c
  exact ⟨logResidualC_memLp_two c, ATK.PlancherelL1L2.fourier_toLp_ae_eq
    (logResidualC_integrable c) (logResidualC_memLp_two c)⟩

noncomputable def residualFourierCompatibility_proved {N : ℕ} (c : Fin N → ℝ) :
    ResidualFourierCompatibility c := by
  have h1 : Integrable (residualLogPullback c) volume := by rw [logPullback_eq_logResidual]; exact logResidualC_integrable c
  have h2 : MemLp (residualLogPullback c) 2 volume := by rw [logPullback_eq_logResidual]; exact logResidualC_memLp_two c
  exact ⟨memLp_one_iff_integrable.mpr h1, h2, ATK.PlancherelL1L2.fourier_toLp_ae_eq h1 h2⟩

#print axioms logResidualC_bound
#print axioms logResidualC_integrable
#print axioms logResidualC_memLp_two
#print axioms fourierIntegralLpCompatibility_proved
#print axioms residualFourierCompatibility_proved
/-- The two original concrete consumer conclusions can now be produced directly. -/
def ClassicalFourierPlancherel : Prop :=
  ∀ (N : ℕ) (c : Fin N → ℝ),
    (∫ u : ℝ, Complex.normSq (logResidualC c u)) =
      ∫ y : ℝ, Complex.normSq (𝓕 (logResidualC c) y)

def ResidualFourierPlancherel : Prop :=
  ∀ {N : ℕ} (c : Fin N → ℝ),
    (∫ u : ℝ, Complex.normSq (residualLogPullback c u)) =
      ∫ y : ℝ, Complex.normSq (𝓕 (residualLogPullback c) y)

theorem classicalFourierPlancherel_proved : ClassicalFourierPlancherel := by
  intro N c
  simpa only [Complex.normSq_eq_norm_sq] using
    (ATK.PlancherelL1L2.integral_norm_sq_fourier (logResidualC_integrable c)
      (logResidualC_memLp_two c)).symm

theorem residualFourierPlancherel_proved : ResidualFourierPlancherel := by
  intro N c
  rw [logPullback_eq_logResidual]
  exact classicalFourierPlancherel_proved N c

theorem lado_eq_logResidualC {N : ℕ} (c : Fin N → ℝ) :
    ATK.MellinPlancherel.lado (residualRepresentativeC c) = logResidualC c := by
  rw [← logPullback_eq_logResidual]
  rfl

theorem residual_energy_to_log {N : ℕ} (c : Fin N → ℝ) :
    (∫ x : ℝ in Ioi 0, ‖residualRepresentativeC c x‖ ^ 2) =
      ∫ u : ℝ, ‖logResidualC c u‖ ^ 2 := by
  rw [ATK.MellinPlancherel.integral_Ioi_eq]
  rw [← lado_eq_logResidualC]
  simp_rw [ATK.MellinPlancherel.norm_sq_lado]

theorem residual_mellin_energy {N : ℕ} (c : Fin N → ℝ) :
    (∫ x : ℝ in Ioi 0, ‖residualRepresentativeC c x‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ τ : ℝ,
          ‖mellin (residualRepresentativeC c) (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 := by
  rw [residual_energy_to_log]
  rw [ATK.PlancherelL1L2.integral_norm_sq_fourier
    (logResidualC_integrable c) (logResidualC_memLp_two c) |>.symm]
  rw [← lado_eq_logResidualC]
  have e : ∫ ξ, ‖𝓕 (ATK.MellinPlancherel.lado (residualRepresentativeC c)) ξ‖ ^ 2 =
      ∫ ξ : ℝ, (fun τ : ℝ => ‖mellin (residualRepresentativeC c)
        (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2) ((2 * Real.pi) * ξ) := by
    congr 1 with ξ
    rw [ATK.MellinPlancherel.fourier_lado]
  rw [e, Measure.integral_comp_mul_left
    (fun τ : ℝ => ‖mellin (residualRepresentativeC c) (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2)
    (2 * Real.pi), abs_of_pos (by positivity), smul_eq_mul]

#print axioms classicalFourierPlancherel_proved
#print axioms residualFourierPlancherel_proved
#print axioms residual_energy_to_log
#print axioms residual_mellin_energy

end MCore.RH.R0

import ATK.PerelmanNSWeightedGain

/-! A direct axial-strain route. The scalar weight and axial density may be
spatial integrals from a faithful Navier–Stokes model; that identification
and the uniform time-integral estimate remain explicit assumptions. -/
noncomputable section
open MeasureTheory Filter
namespace ATK.PerelmanNSAxialGain
open ATK.PerelmanNSFieldReplay ATK.PerelmanNSWeightedGain

variable {X : Type*} [MeasurableSpace X]

/-- A.e. axial bound gives the whole stretching inequality with no Young loss. -/
theorem axial_integral_bound (μ : Measure X) (w q : X → ℝ) (A : ℝ)
    (hw : 0 ≤ᵐ[μ] w) (hq : ∀ᵐ x ∂μ, q x ≤ A)
    (hwi : Integrable w μ) (hprod : Integrable (fun x => w x*q x) μ) :
    (∫ x, w x*q x ∂μ) ≤ A * ∫ x, w x ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae hprod (hwi.const_mul A)
  filter_upwards [hw, hq] with x hx hqx
  calc
    w x*q x ≤ w x*A := mul_le_mul_of_nonneg_left hqx hx
    _ = A*w x := mul_comm _ _

/-- Replacement by positive axial strain is a valid integral comparison. -/
theorem positive_axial_bound (μ : Measure X) (w q : X → ℝ)
    (hw : 0 ≤ᵐ[μ] w) (hprod : Integrable (fun x => w x*q x) μ)
    (hpos : Integrable (fun x => w x*max (q x) 0) μ) :
    (∫ x, w x*q x ∂μ) ≤ ∫ x, w x*max (q x) 0 ∂μ := by
  apply integral_mono_ae hprod hpos
  filter_upwards [hw] with x hx
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hx

/-- Zero total enstrophy implies zero weighted signed axial stretching.
This uses the actual integral weight, not a nonzero denominator assumption. -/
theorem zero_weight_stretch (μ : Measure X) (w q : X → ℝ)
    (hw : 0 ≤ᵐ[μ] w) (hwi : Integrable w μ)
    (h0 : (∫ x, w x ∂μ) = 0) :
    (∫ x, w x*q x ∂μ) = 0 := by
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hw hwi).mp h0
  have hprod : (fun x => w x*q x) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hzero] with x hx
    simpa only [Pi.zero_apply, hx, zero_mul]
  rw [integral_congr_ae hprod, integral_zero]

/-- A weighted mean of the positive axial strain is less demanding than
a spatial essential supremum. The zero-weight branch is fixed at 0. -/
def axialMean (μ : Measure X) (w q : X → ℝ) : ℝ :=
    (∫ x, w x*max (q x) 0 ∂μ) / (∫ x, w x ∂μ)

theorem axialMean_nonneg (μ : Measure X) (w q : X → ℝ)
    (hw : 0 ≤ᵐ[μ] w) : 0 ≤ axialMean μ w q := by
  unfold axialMean
  apply div_nonneg
  · apply integral_nonneg_of_ae
    filter_upwards [hw] with x hx
    exact mul_nonneg hx (le_max_right _ _)
  · exact integral_nonneg_of_ae hw

theorem axialMean_bound (μ : Measure X) (w q : X → ℝ)
    (hw : 0 ≤ᵐ[μ] w) (hwi : Integrable w μ)
    (hprod : Integrable (fun x => w x*q x) μ)
    (hpos : Integrable (fun x => w x*max (q x) 0) μ) :
    (∫ x, w x*q x ∂μ) ≤ axialMean μ w q*(∫ x, w x ∂μ) := by
  by_cases h0 : (∫ x, w x ∂μ) = 0
  · rw [zero_weight_stretch μ w q hw hwi h0, h0, mul_zero]
  · unfold axialMean
    rw [div_mul_cancel₀ _ h0]
    exact positive_axial_bound μ w q hw hprod hpos

theorem axialMean_le_sup_bound (μ : Measure X) (w q : X → ℝ) (A : ℝ)
    (hA : 0 ≤ A) (hw : 0 ≤ᵐ[μ] w) (hwi : Integrable w μ)
    (hpos : Integrable (fun x => w x*max (q x) 0) μ)
    (hq : ∀ᵐ x ∂μ, q x ≤ A) : axialMean μ w q ≤ A := by
  by_cases h0 : (∫ x, w x ∂μ) = 0
  · simp [axialMean, h0, hA]
  · unfold axialMean
    have hp : 0 < ∫ x, w x ∂μ :=
      lt_of_le_of_ne (integral_nonneg_of_ae hw) (Ne.symm h0)
    rw [div_le_iff₀ hp]
    apply axial_integral_bound μ w (fun x => max (q x) 0) A hw _ hwi hpos
    filter_upwards [hq] with x hx
    exact max_le hx hA

/-- Exact historical depletion field, parameter θ=0: no absorption loss.
The coefficient is the actual weighted mean, not a dummy constant. -/
def depletion_of_axial_mean (d : EnstrophyState) (μ : Measure X)
    (w q : ℝ → X → ℝ) (hw : ∀ t, 0 ≤ᵐ[μ] w t)
    (hwi : ∀ t, Integrable (w t) μ)
    (hprod : ∀ t, Integrable (fun x => w t x*q t x) μ)
    (hpos : ∀ t, Integrable (fun x => w t x*max (q t x) 0) μ)
    (hy : ∀ t, d.y t = ∫ x, w t x ∂μ)
    (hs : ∀ t, d.stretch t = ∫ x, w t x*q t x ∂μ)
    (ha : ∀ t, d.a t = axialMean μ (w t) (q t))
    (hbal : ∀ t, d.yDerivative t / 2 + ν*d.z t = d.stretch t) :
    SignedDepletion d where
  θValue := 0
  hθ0 := le_rfl
  hθ1 := by norm_num
  balance := hbal
  stretching := by
    intro t
    rw [hs, ha, hy]
    simp only [zero_mul, zero_add]
    exact axialMean_bound μ (w t) (q t) (hw t) (hwi t) (hprod t) (hpos t)

theorem differential_of_axial_mean (d : EnstrophyState) (μ : Measure X)
    (w q : ℝ → X → ℝ) (hw : ∀ t, 0 ≤ᵐ[μ] w t)
    (hwi : ∀ t, Integrable (w t) μ)
    (hprod : ∀ t, Integrable (fun x => w t x*q t x) μ)
    (hpos : ∀ t, Integrable (fun x => w t x*max (q t x) 0) μ)
    (hy : ∀ t, d.y t = ∫ x, w t x ∂μ)
    (hs : ∀ t, d.stretch t = ∫ x, w t x*q t x ∂μ)
    (ha : ∀ t, d.a t = axialMean μ (w t) (q t))
    (hbal : ∀ t, d.yDerivative t / 2 + ν*d.z t = d.stretch t) :
    ∀ t, d.yDerivative t + 2*ν*d.z t ≤ 2*d.a t*d.y t := by
  have h := G2_differential d
    (depletion_of_axial_mean d μ w q hw hwi hprod hpos hy hs ha hbal)
  intro t
  have hh := h t
  change d.yDerivative t + 2*(1-0)*ν*d.z t ≤ 2*d.a t*d.y t at hh
  simpa only [sub_zero, mul_one] using hh

theorem axial_mean_gronwall (d : EnstrophyState) (μ : Measure X)
    (w q : ℝ → X → ℝ) (hw : ∀ t, 0 ≤ᵐ[μ] w t)
    (hwi : ∀ t, Integrable (w t) μ)
    (hprod : ∀ t, Integrable (fun x => w t x*q t x) μ)
    (hpos : ∀ t, Integrable (fun x => w t x*max (q t x) 0) μ)
    (hy : ∀ t, d.y t = ∫ x, w t x ∂μ)
    (hs : ∀ t, d.stretch t = ∫ x, w t x*q t x ∂μ)
    (ha : ∀ t, d.a t = axialMean μ (w t) (q t))
    (hbal : ∀ t, d.yDerivative t / 2 + ν*d.z t = d.stretch t)
    (T : ℝ) (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt d.y (d.yDerivative t) t)
    (haCont : Continuous d.a) :
    ∀ t ∈ Set.Icc 0 T, d.y t ≤ d.y 0 * Real.exp (2 * ∫ s in 0..t, d.a s) :=
  gronwall_of_signed_depletion d
    (depletion_of_axial_mean d μ w q hw hwi hprod hpos hy hs ha hbal)
    T hT hderiv haCont

/-- Three-dimensional Euclidean quadratic form, with actual symmetric
velocity-gradient tensor furnished below. -/
def stretch3 (J : Fin 3 → Fin 3 → ℝ) (ω : Fin 3 → ℝ) : ℝ :=
  ω 0*(J 0 0*ω 0 + J 0 1*ω 1 + J 0 2*ω 2) +
  ω 1*(J 1 0*ω 0 + J 1 1*ω 1 + J 1 2*ω 2) +
  ω 2*(J 2 0*ω 0 + J 2 1*ω 1 + J 2 2*ω 2)

def strain3 (J : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => (J i j+J j i)/2

def weight3 (ω : Fin 3 → ℝ) : ℝ := (ω 0)^2+(ω 1)^2+(ω 2)^2

def direction3 (ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ω i/Real.sqrt (weight3 ω)

theorem weight3_nonneg (ω : Fin 3 → ℝ) : 0 ≤ weight3 ω := by
  unfold weight3
  positivity

theorem strain_symmetry (J : Fin 3 → Fin 3 → ℝ) (ω : Fin 3 → ℝ) :
    stretch3 J ω = stretch3 (strain3 J) ω := by
  unfold stretch3 strain3
  ring

/-- Exact pointwise normalization, including the zero-vorticity branch. -/
theorem stretch3_axial_identity (J : Fin 3 → Fin 3 → ℝ) (ω : Fin 3 → ℝ) :
    stretch3 J ω = weight3 ω * stretch3 (strain3 J) (direction3 ω) := by
  by_cases h0 : weight3 ω = 0
  · have h00 : ω 0 = 0 := by
      unfold weight3 at h0
      nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)]
    have h01 : ω 1 = 0 := by
      unfold weight3 at h0
      nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)]
    have h02 : ω 2 = 0 := by
      unfold weight3 at h0
      nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)]
    simp [stretch3, h0, h00, h01, h02]
  · have hr : Real.sqrt (weight3 ω) ≠ 0 :=
      (Real.sqrt_pos.2 (lt_of_le_of_ne (weight3_nonneg ω) (Ne.symm h0))).ne'
    have hsq := Real.sq_sqrt (weight3_nonneg ω)
    rw [strain_symmetry J ω]
    conv_rhs => rw [← hsq]
    unfold stretch3 direction3
    field_simp
    <;> ring

/-- From actual three-dimensional pointwise fields to the spatial integral
identity. No differentiability or PDE-specific identification is implicit. -/
theorem stretching_integral_axial_identity (μ : Measure X)
    (J : X → Fin 3 → Fin 3 → ℝ) (ω : X → Fin 3 → ℝ) :
    (∫ x, stretch3 (J x) (ω x) ∂μ) =
      ∫ x, weight3 (ω x) * stretch3 (strain3 (J x)) (direction3 (ω x)) ∂μ := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => stretch3_axial_identity (J x) (ω x)

/-- The repaired historical consumer can now receive the actual vector
quadratic form without separately assuming the axial identity. -/
def depletion_of_vector_axial (d : EnstrophyState) (μ : Measure X)
    (J : ℝ → X → Fin 3 → Fin 3 → ℝ) (ω : ℝ → X → Fin 3 → ℝ)
    (hwi : ∀ t, Integrable (fun x => weight3 (ω t x)) μ)
    (hprod : ∀ t, Integrable (fun x => stretch3 (J t x) (ω t x)) μ)
    (hpos : ∀ t, Integrable
      (fun x => weight3 (ω t x) * max (stretch3 (strain3 (J t x)) (direction3 (ω t x))) 0) μ)
    (hy : ∀ t, d.y t = ∫ x, weight3 (ω t x) ∂μ)
    (hs : ∀ t, d.stretch t = ∫ x, stretch3 (J t x) (ω t x) ∂μ)
    (ha : ∀ t, d.a t = axialMean μ (fun x => weight3 (ω t x))
      (fun x => stretch3 (strain3 (J t x)) (direction3 (ω t x))))
    (hbal : ∀ t, d.yDerivative t / 2 + ν*d.z t = d.stretch t) :
    SignedDepletion d := by
  apply depletion_of_axial_mean d μ
    (fun t x => weight3 (ω t x))
    (fun t x => stretch3 (strain3 (J t x)) (direction3 (ω t x)))
  · exact fun _ => Filter.Eventually.of_forall fun _ => weight3_nonneg _
  · exact hwi
  · intro t
    refine (hprod t).congr ?_
    exact Filter.Eventually.of_forall fun x => stretch3_axial_identity (J t x) (ω t x)
  · exact hpos
  · exact hy
  · intro t
    rw [hs, stretching_integral_axial_identity μ (J t) (ω t)]
  · exact ha
  · exact hbal

end ATK.PerelmanNSAxialGain
#print axioms ATK.PerelmanNSAxialGain.axial_integral_bound
#print axioms ATK.PerelmanNSAxialGain.positive_axial_bound
#print axioms ATK.PerelmanNSAxialGain.zero_weight_stretch
#print axioms ATK.PerelmanNSAxialGain.axialMean_nonneg
#print axioms ATK.PerelmanNSAxialGain.axialMean_bound
#print axioms ATK.PerelmanNSAxialGain.axialMean_le_sup_bound
#print axioms ATK.PerelmanNSAxialGain.depletion_of_axial_mean
#print axioms ATK.PerelmanNSAxialGain.differential_of_axial_mean
#print axioms ATK.PerelmanNSAxialGain.axial_mean_gronwall

#print axioms ATK.PerelmanNSAxialGain.weight3_nonneg
#print axioms ATK.PerelmanNSAxialGain.strain_symmetry
#print axioms ATK.PerelmanNSAxialGain.stretch3_axial_identity
#print axioms ATK.PerelmanNSAxialGain.stretching_integral_axial_identity

#print axioms ATK.PerelmanNSAxialGain.depletion_of_vector_axial

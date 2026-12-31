import ATK.ParametricDifferentialIntegral
import ATK.ParametricSymmetricInvariants

namespace ATK.ParametricCore
namespace DifferentialIntegral
open MeasureTheory Set
open scoped BigOperators

noncomputable def momentDerivative {n : ℕ}
    (theta d : Fin n → ℝ → ℝ) (k : ℕ) (t : ℝ) :=
  ∑ i, (k:ℝ)*theta i t^(k-1)*d i t

/-- Second derivative with no negative natural exponent: the displayed
formula applies to k+2. The k=0,1 cases are separate. -/
theorem moment_second_derivative {n : ℕ} (theta d dd : Fin n → ℝ → ℝ)
    (k : ℕ) (t : ℝ) (h : ∀ i,HasDerivAt (theta i) (d i t) t)
    (hd : ∀ i,HasDerivAt (d i) (dd i t) t) :
    HasDerivAt (momentDerivative theta d (k+2))
      (∑ i, ((k+2:ℕ):ℝ) * (((k+1:ℕ):ℝ)*theta i t^k*(d i t)^2+
        theta i t^(k+1)*dd i t)) t := by
  unfold momentDerivative
  apply HasDerivAt.fun_sum
  intro i _
  have hp := ((h i).pow (k+1)).mul (hd i)
  have hc := hp.const_mul ((k+2:ℕ):ℝ)
  have he : k+2-1=k+1 := by omega
  convert hc using 1
  · funext y
    simp only [he, Pi.mul_apply,Pi.pow_apply]
    ring
  · simp only [Nat.add_sub_cancel,Pi.mul_apply,Pi.pow_apply]
    ring

theorem moment_second_derivative_one {n : ℕ} (theta d dd : Fin n → ℝ → ℝ)
    (t : ℝ) (hd : ∀ i,HasDerivAt (d i) (dd i t) t) :
    HasDerivAt (momentDerivative theta d 1) (∑ i,dd i t) t := by
  have he : momentDerivative theta d 1 = (fun y => ∑ i, d i y) := by
    funext y
    simp [momentDerivative]
  rw [he]
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hd i)

noncomputable def energy (g w : ℝ → ℝ) (a b : ℝ) :=
  ∫ t in a..b, g t^2*w t

noncomputable def crossVector {n : ℕ} (theta : Fin n → ℝ → ℝ) (g w : ℝ → ℝ)
    (a b : ℝ) : Fin n → ℝ := fun i => ∫ t in a..b, theta i t*g t*w t

theorem cross_combo_integral {n : ℕ} (theta : Fin n → ℝ → ℝ) (g w : ℝ → ℝ)
    (a b : ℝ) (v : Fin n → ℝ) (ht : ∀ i,Continuous (theta i))
    (hg : Continuous g) (hw : Continuous w) :
    (∫ t in a..b, g t*combo theta v t*w t)=v ⬝ᵥ crossVector theta g w a b := by
  calc
    (∫ t in a..b, g t*combo theta v t*w t) =
      ∫ t in a..b, ∑ i : Fin n, v i*(theta i t*g t*w t) := by
      apply intervalIntegral.integral_congr
      intro t _
      change g t*(∑ i : Fin n, v i*theta i t)*w t=_
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_finset_sum]
      · simp only [crossVector,dotProduct,intervalIntegral.integral_const_mul]
      · intro i _
        exact (by fun_prop : Continuous (fun t => v i*(theta i t*g t*w t))).intervalIntegrable a b

/-- Exact residual decomposition, all cross terms included. -/
theorem residual_energy_exact {n : ℕ} (theta : Fin n → ℝ → ℝ) (g w : ℝ → ℝ)
    (a b : ℝ) (v : Fin n → ℝ) (ht : ∀ i,Continuous (theta i))
    (hg : Continuous g) (hw : Continuous w) :
    (∫ t in a..b, (g t-combo theta v t)^2*w t)=
      energy g w a b + v ⬝ᵥ (gram theta w a b).mulVec v -
        2*(v ⬝ᵥ crossVector theta g w a b) := by
  have hc := combo_continuous theta v ht
  calc
    (∫ t in a..b, (g t-combo theta v t)^2*w t) =
      ∫ t in a..b, (g t^2*w t+(combo theta v t)^2*w t)-2*(g t*combo theta v t*w t) := by
      apply intervalIntegral.integral_congr
      intro t _
      change (g t-combo theta v t)^2*w t=_
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun t => g t^2*w t+(combo theta v t)^2*w t)).intervalIntegrable a b)
        ((by fun_prop : Continuous (fun t => (2:ℝ)*(g t*combo theta v t*w t))).intervalIntegrable a b)]
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun t => g t^2*w t)).intervalIntegrable a b)
        ((by fun_prop : Continuous (fun t => (combo theta v t)^2*w t)).intervalIntegrable a b)]
      rw [intervalIntegral.integral_const_mul,←gram_quadratic_exact theta w a b v ht hw,
        cross_combo_integral theta g w a b v ht hg hw]
      rfl

/-- Actual candidate coefficients and exact necessary-and-sufficient
residual test for representation. The inverse is used only when invertible. -/
noncomputable def coefficient {n : ℕ} (theta : Fin n → ℝ → ℝ) (g w : ℝ → ℝ)
    (a b : ℝ) : Fin n → ℝ :=
  (gram theta w a b)⁻¹.mulVec (crossVector theta g w a b)

theorem coefficient_normal {n : ℕ} (theta : Fin n → ℝ → ℝ) (g w : ℝ → ℝ)
    (a b : ℝ) (hd : (gram theta w a b).det≠0) :
    (gram theta w a b).mulVec (coefficient theta g w a b)=crossVector theta g w a b := by
  unfold coefficient
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

theorem coefficient_residual_iff {n : ℕ} (theta : Fin n → ℝ → ℝ) (g w : ℝ → ℝ)
    {a b : ℝ} (hab : a<b) (ht : ∀ i,Continuous (theta i))
    (hg : Continuous g) (hw : Continuous w) (hp : ∀ t ∈ Icc a b,0<w t)
    (hd : (gram theta w a b).det≠0) :
    energy g w a b - (coefficient theta g w a b ⬝ᵥ crossVector theta g w a b)=0 ↔
      ∀ t ∈ Icc a b, g t=combo theta (coefficient theta g w a b) t := by
  let c := coefficient theta g w a b
  have he := residual_energy_exact theta g w a b c ht hg hw
  rw [coefficient_normal theta g w a b hd] at he
  have he' : (∫ t in a..b, (g t-combo theta c t)^2*w t)=
      energy g w a b-c ⬝ᵥ crossVector theta g w a b := by linarith only [he]
  change energy g w a b-c ⬝ᵥ crossVector theta g w a b=0 ↔ _
  rw [←he']
  exact pair_integral_zero_iff g (combo theta c) w hab hg
    (combo_continuous theta c ht) hw hp

/-- Finite, genuine weighted variance: determinants are strictly positive
for the independent functions 1 and t. -/
noncomputable def scalarMoment (w : ℝ → ℝ) (a b : ℝ) (k : ℕ) : ℝ :=
  ∫ t in a..b, t^k*w t

noncomputable def affineBasis (i : Fin 2) (t : ℝ) : ℝ := if i=0 then 1 else t

theorem affineBasis_continuous : ∀ i, Continuous (affineBasis i) := by
  intro i
  by_cases h : i=0
  · unfold affineBasis; simp only [h,if_true]; exact continuous_const
  · unfold affineBasis; simp only [h,if_false]; exact continuous_id

theorem affineBasis_independent {a b : ℝ} (hab : a<b) (v : Fin 2 → ℝ)
    (h : ∀ t ∈ Icc a b, combo affineBasis v t=0) : v=0 := by
  have ha := h a ⟨le_rfl,hab.le⟩
  have hb := h b ⟨hab.le,le_rfl⟩
  simp [combo,Fin.sum_univ_two,affineBasis] at ha hb
  have he : v 1*(b-a)=0 := by linarith [ha,hb]
  have h1 : v 1=0 := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hab.ne')
  have h0 : v 0=0 := by rw [h1,zero_mul,add_zero] at ha; exact ha
  funext i
  fin_cases i <;> assumption

theorem affine_gram_det_exact (w : ℝ → ℝ) (a b : ℝ) :
    (gram affineBasis w a b).det =
      scalarMoment w a b 0*scalarMoment w a b 2-(scalarMoment w a b 1)^2 := by
  rw [Matrix.det_fin_two]
  simp [gram,affineBasis,scalarMoment,pow_two]

theorem variance_numerator_pos (w : ℝ → ℝ) {a b : ℝ}
    (hab : a<b) (hw : Continuous w) (hp : ∀ t∈Icc a b,0<w t) :
    0 < scalarMoment w a b 0*scalarMoment w a b 2-(scalarMoment w a b 1)^2 := by
  have hs := gram_posSemidef affineBasis w hab.le affineBasis_continuous hw
    (fun t ht => (hp t ht).le)
  have hd : (gram affineBasis w a b).det≠0 := by
    intro hz
    obtain ⟨v,hv,hk⟩ := (gram_det_zero_iff affineBasis w hab affineBasis_continuous hw hp).mp hz
    exact hv (affineBasis_independent hab v hk)
  rw [←affine_gram_det_exact w a b]
  exact (hs.posDef_iff_det_ne_zero.mpr hd).det_pos

#print axioms moment_second_derivative
#print axioms moment_second_derivative_one
#print axioms cross_combo_integral
#print axioms residual_energy_exact
#print axioms coefficient_normal
#print axioms coefficient_residual_iff
#print axioms affineBasis_continuous
#print axioms affineBasis_independent
#print axioms affine_gram_det_exact
#print axioms variance_numerator_pos
end DifferentialIntegral
end ATK.ParametricCore

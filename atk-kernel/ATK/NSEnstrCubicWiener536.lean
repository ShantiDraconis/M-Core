import ATK.NSSpectralEnergyWindow
import ATK.NSEnergyWindowBudget535
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Genuine Fourier enstrophy cubic envelope. This is a continuation gate
for attained Navier–Stokes solutions, not an unconditional global bound.
The singular frequency zero is a separate null fiber; the original
velocity value there is not approximated or identified with a small value. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Real Set Filter Topology
open ATK.LigacaoNS ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSEquacao
  ATK.NSEnergia ATK.NSContinua ATK.NSSpectralEnergyWindow

namespace ATK.NSEnstrCubicWiener536

noncomputable def lineWeight (s r : ℝ) : ℝ := (1+(s*r)^2)⁻¹
noncomputable def wienerInverseWeight (s : ℝ) (ξ : E3) : ℝ :=
  (‖ξ‖^2*(1+s^2*‖ξ‖^2))⁻¹

theorem lineWeight_integrable {s : ℝ} (hs : 0<s) : Integrable (lineWeight s) := by
  exact integrable_inv_one_add_mul_sq hs.ne'

theorem lineWeight_integral {s : ℝ} (hs : 0<s) :
    (∫ r in Ioi (0:ℝ), lineWeight s r) = π/(2*s) := by
  unfold lineWeight
  rw [integral_comp_mul_left_Ioi (fun r : ℝ => (1+r^2)⁻¹) 0 hs,
    mul_zero, integral_Ioi_inv_one_add_sq]
  simp only [Real.arctan_zero,sub_zero,smul_eq_mul]
  field_simp [hs.ne']
  <;> ring

theorem wienerInverseWeight_integrable {s : ℝ} (hs : 0<s) :
    Integrable (wienerInverseWeight s) := by
  unfold wienerInverseWeight
  rw [integrable_fun_norm_addHaar volume
    (f:=fun r : ℝ => (r^2*(1+s^2*r^2))⁻¹)]
  have hdim : Module.finrank ℝ E3=3 := by simp [E3]
  rw [hdim]
  refine (lineWeight_integrable hs).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro r hr
  have hr' : 0<r := hr
  unfold lineWeight
  simp only [Nat.reduceSubDiff,smul_eq_mul]
  field_simp [hr'.ne'] <;> ring

theorem wienerInverseWeight_integral {s : ℝ} (hs : 0<s) :
    (∫ ξ : E3, wienerInverseWeight s ξ) = 2*π^2/s := by
  unfold wienerInverseWeight
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => (r^2*(1+s^2*r^2))⁻¹)]
  have hdim : Module.finrank ℝ E3=3 := by simp [E3]
  rw [hdim,measureReal_def,EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤π*4/3),smul_eq_mul]
  have he : (∫ r in Ioi (0:ℝ), r^2*((1+s^2*r^2)⁻¹*(r^2)⁻¹)) =
      ∫ r in Ioi (0:ℝ), lineWeight s r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0<r := hr
    unfold lineWeight
    field_simp [hr'.ne'] <;> ring
  rw [he,lineWeight_integral hs]
  ring

/-- Weighted Cauchy–Schwarz in R³. Integrals ignore only the exact
measure-zero singular frequency. The original f(0) is not changed. -/
theorem L1_sq_enstrophy_scale {f : E3→C3} (hf : Continuous f) {C s : ℝ}
    (hC : Cota 4 C f) (hs : 0<s) :
    (L1 f)^2 ≤ (2*π^2/s)*(Q 1 f+s^2*Q 2 f) := by
  let F : E3→ℝ := fun ξ => if ξ=0 then 0 else ‖f ξ‖
  let A : E3→ℝ := fun ξ => ‖ξ‖^2*‖f ξ‖^2+s^2*(‖ξ‖^4*‖f ξ‖^2)
  let B := wienerInverseWeight s
  have hA1 : Integrable (fun ξ : E3 => ‖ξ‖^2*‖f ξ‖^2) :=
    integrable_Q (m:=4) (k:=1) (by decide) hf hC
  have hA2 : Integrable (fun ξ : E3 => ‖ξ‖^4*‖f ξ‖^2) :=
    integrable_Q (m:=4) (k:=2) (by decide) hf hC
  have hA : Integrable A := hA1.add (hA2.const_mul _)
  have hB : Integrable B := wienerInverseWeight_integrable hs
  have hFm : Measurable F := Measurable.ite (measurableSet_singleton (0:E3)) measurable_const hf.norm.measurable
  have hF0 : ∀ ξ, 0≤F ξ := fun ξ => by unfold F; split <;> positivity
  have hAB (ξ : E3) : (F ξ)^2 ≤ A ξ*B ξ := by
    by_cases hz : ξ=0
    · subst ξ
      simp [F,A,B,wienerInverseWeight]
    · unfold F A B wienerInverseWeight
      rw [if_neg hz]
      have hn : 0<‖ξ‖ := norm_pos_iff.mpr hz
      have hD : 0<‖ξ‖^2*(1+s^2*‖ξ‖^2) := by positivity
      apply le_of_eq
      rw [← div_eq_mul_inv]
      field_simp [hD.ne']
      <;> ring
  have hCS := integral_sq_le_product hFm hA hB hF0
    (fun ξ => by dsimp [A]; positivity)
    (fun ξ => by dsimp [B,wienerInverseWeight]; positivity) hAB
  have hF : (∫ ξ, F ξ) = L1 f := by
    unfold L1
    apply integral_congr_ae
    have hzero : ∀ᵐ ξ : E3, ξ≠0 := by
      rw [ae_iff]
      simpa only [not_not,Set.setOf_eq_eq_singleton] using
        (measure_singleton (μ:=volume) (0:E3))
    filter_upwards [hzero] with ξ hξ
    simp [F,hξ]
  have hAI : (∫ ξ, A ξ) = Q 1 f+s^2*Q 2 f := by
    dsimp [A]
    rw [integral_add hA1 (hA2.const_mul _),integral_const_mul]
    rfl
  rw [hF,hAI,show (∫ ξ,B ξ)=2*π^2/s from wienerInverseWeight_integral hs] at hCS
  rw [mul_comm]
  exact hCS.2

/-- Scale choice is an independently derived positive parameter, not a fit
to the desired enstrophy conclusion. -/
theorem scale_balances {x z : ℝ} (hx : 0<x) (hz : 0<z) :
    let s := sqrt (x/z)
    0<s ∧ s*z=sqrt (x*z) ∧ x/s=sqrt (x*z) ∧
      (x+s^2*z)/s=2*sqrt (x*z) := by
  let s := sqrt (x/z)
  have hs : 0<s := sqrt_pos.2 (div_pos hx hz)
  have hs2 : s^2=x/z := sq_sqrt (div_nonneg hx.le hz.le)
  have hxz : 0≤x*z := by positivity
  have h1 : (s*z)^2=x*z := by rw [mul_pow,hs2]; field_simp [hz.ne'] <;> ring
  have h2 : s*z=sqrt (x*z) := by
    rw [← h1,sqrt_sq (by positivity)]
  have h3 : x/s=s*z := by
    apply (div_eq_iff hs.ne').mpr
    calc x = (x/z)*z := by field_simp
      _ = s^2*z := by rw [hs2]
      _ = s*z*s := by ring
  refine ⟨hs,h2,h3.trans h2,?_⟩
  rw [add_div]
  have he : s^2*z/s=s*z := by field_simp [hs.ne'] <;> ring
  rw [he,h3,h2]
  ring

/-- Polynomial certificate of the exact maximum in the remaining
palinstrophy variable. It avoids optimization by floating point. -/
theorem quartic_cubic_envelope (c u w : ℝ) (hc : 0<c) (hu : 0≤u) (hw : 0≤w) :
    -2*c*w^4+16*π^2*u^3*w^3 ≤ (864*π^8/c^3)*u^12 := by
  let a := 6*π^2*u^3/c
  have ha : 0≤a := by positivity [pi_pos.le]
  have he : (864*π^8/c^3)*u^12-(-2*c*w^4+16*π^2*u^3*w^3) =
      2*c*(w-a)^2*(w^2+(2/3:ℝ)*a*w+(1/3:ℝ)*a^2) := by
    dsimp [a]
    field_simp [hc.ne']
    <;> ring
  have hn : 0≤2*c*(w-a)^2*(w^2+(2/3:ℝ)*a*w+(1/3:ℝ)*a^2) := by positivity
  linarith only [he,hn]

/-- Exact cubic coefficient for the native Fourier enstrophy. Both zero
coordinate branches remain separate and avoid division by zero. -/
theorem native_enstrophy_derivative_cubic {c T : ℝ} {v : E3×ℝ→C3}
    (h : SolF c T v) {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ ξ, ‖ξ‖^(2*1)*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))) ≤
      (864*π^8/c^3)*(Q 1 (fun ξ => v (ξ,t)))^3 := by
  let f := fun ξ => v (ξ,t)
  let x := Q 1 f
  let z := Q 2 f
  let L := L1 f
  have hx : 0≤x := Q_nonneg _ _
  have hz : 0≤z := Q_nonneg _ _
  obtain ⟨C,hC⟩ := h.pesos_slice ht 4
  have hc : 0<c := h.hc
  have hCS := ATK.NSSmallDataO3.q1_sq_le (h.cont_slice ht) hC
  by_cases hx0 : x=0
  · have hd := ATK.NSSmallDataO3.derivative_bound h ht
    change _ ≤ -c*z+16*π^2*L^2*x/c at hd
    change _ ≤ (864*π^8/c^3)*x^3
    rw [hx0] at hd ⊢
    simp at hd ⊢
    linarith [mul_nonneg hc.le hz]
  have hxpos : 0<x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hzpos : 0<z := by
    by_contra! hn
    have hz0 : z=0 := le_antisymm hn hz
    change x^2≤Q 0 f*z at hCS
    rw [hz0,mul_zero] at hCS
    nlinarith
  let s := sqrt (x/z)
  obtain ⟨hs,hbal1,hbal2,hbal3⟩ := scale_balances hxpos hzpos
  change 0<s at hs
  change s*z=sqrt (x*z) at hbal1
  change x/s=sqrt (x*z) at hbal2
  change (x+s^2*z)/s=2*sqrt (x*z) at hbal3
  have hL2 := L1_sq_enstrophy_scale (h.cont_slice ht) hC hs
  change L^2≤(2*π^2/s)*(x+s^2*z) at hL2
  have hL2' : L^2 ≤ 4*π^2*sqrt (x*z) := by
    have he : (2*π^2/s)*(x+s^2*z)=2*π^2*((x+s^2*z)/s) := by ring
    rw [he,hbal3] at hL2
    linarith
  let u := sqrt (sqrt x)
  let w := sqrt (sqrt z)
  have hu : 0≤u := sqrt_nonneg _
  have hw : 0≤w := sqrt_nonneg _
  have hu2 : u^2=sqrt x := sq_sqrt (sqrt_nonneg _)
  have hw2 : w^2=sqrt z := sq_sqrt (sqrt_nonneg _)
  have hu4 : u^4=x := by rw [show u^4=(u^2)^2 by ring,hu2,sq_sqrt hx]
  have hw4 : w^4=z := by rw [show w^4=(w^2)^2 by ring,hw2,sq_sqrt hz]
  have hroot : sqrt (x*z)=u^2*w^2 := by rw [sqrt_mul hx,hu2,hw2]
  have hL : L ≤ 2*π*u*w := by
    apply (sq_le_sq₀ (L1_nonneg _) (by positivity)).mp
    rw [hroot] at hL2'
    nlinarith only [hL2']
  have hd := enstrofia_deriv_le h ht hs
  change _ ≤ -(2*c)*z+4*π*(L*(s*z+x/s)) at hd
  rw [hbal1,hbal2,hroot] at hd
  have hprod : 4*π*(L*(u^2*w^2+u^2*w^2)) ≤ 16*π^2*u^3*w^3 := by
    calc
      _ ≤ 4*π*((2*π*u*w)*(u^2*w^2+u^2*w^2)) := by gcongr
      _ = _ := by ring
  have hmax := quartic_cubic_envelope c u w hc hu hw
  have hu12 : u^12=x^3 := by rw [show u^12=(u^4)^3 by ring,hu4]
  rw [hw4,hu12] at hmax
  change _ ≤ (864*π^8/c^3)*x^3
  linarith only [hd,hprod,hmax]

#print axioms lineWeight_integral
#print axioms wienerInverseWeight_integrable
#print axioms wienerInverseWeight_integral
#print axioms L1_sq_enstrophy_scale
#print axioms scale_balances
#print axioms quartic_cubic_envelope
#print axioms native_enstrophy_derivative_cubic
end ATK.NSEnstrCubicWiener536

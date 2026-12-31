import ATK.NSEnstrZeroPersistence537

/-! Exact actual attained Fourier enstrophy joint evolution. The normalized
viscous rate uses the physical palinstrophy moment, retaining an explicit
zero-enstrophy branch. No arbitrary scalar surrogate or global NS regularity. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Real Filter Topology
open ATK.LigacaoNS ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSEquacao ATK.NSEnergia ATK.NSContinua
namespace ATK.NSJointEnstrophyBalance539

/-- The exact nonnegative first moment being zero forces the higher
moment to be zero on genuine integrable slices, by a.e. equality and
multiplication of the original integrand. -/
theorem Q2_eq_zero_of_Q1_zero {f : E3→C3} {C : ℝ}
    (hf : Continuous f) (hC : Cota 4 C f) (hz : Q 1 f=0) :
    Q 2 f=0 := by
  have hi : Integrable (fun ξ : E3 => ‖ξ‖^2*‖f ξ‖^2) :=
    integrable_Q (m:=4) (k:=1) (by decide) hf hC
  have h0 : (∫ ξ : E3, ‖ξ‖^2*‖f ξ‖^2)=0 := hz
  have hae : (fun ξ : E3 => ‖ξ‖^2*‖f ξ‖^2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hi).mp h0
  unfold Q
  calc
    (∫ ξ : E3, ‖ξ‖^(2*2)*‖f ξ‖^2) = ∫ ξ : E3, 0 := by
      apply integral_congr_ae
      filter_upwards [hae] with ξ hξ
      change ‖ξ‖^4*‖f ξ‖^2=0
      have hξ' : ‖ξ‖^2*‖f ξ‖^2=0 := hξ
      rw [show ‖ξ‖^4*‖f ξ‖^2=‖ξ‖^2*(‖ξ‖^2*‖f ξ‖^2) by ring,hξ',mul_zero]
    _ = 0 := integral_zero _ _

/-- Viscous factor with exact nonzero branch; no undefined quotient at
zero. The original higher moment remains a separate object. -/
noncomputable def viscousRate (c : ℝ) (f : E3→C3) : ℝ :=
    if Q 1 f=0 then 0 else (2*c*Q 2 f)/(Q 1 f)

theorem viscousRate_nonneg {c : ℝ} (hc : 0≤c) (f : E3→C3) :
    0≤viscousRate c f := by
  unfold viscousRate
  split
  · exact le_rfl
  · positivity [Q_nonneg 1 f,Q_nonneg 2 f]

/-- Product of the normalized viscous factor with actual enstrophy
recovers the entire exact dissipation, including zero-enstrophy branch. -/
theorem viscousRate_mul_Q1 {c : ℝ} {f : E3→C3} {C : ℝ}
    (hf : Continuous f) (hC : Cota 4 C f) :
    viscousRate c f*Q 1 f = (2*c)*Q 2 f := by
  unfold viscousRate
  by_cases hz : Q 1 f=0
  · have hz2 := Q2_eq_zero_of_Q1_zero hf hC hz
    simp [hz,hz2]
  · rw [if_neg hz,div_mul_cancel₀ _ hz]

noncomputable def nativeDerivative (c : ℝ) (v : E3×ℝ→C3) (t : ℝ) : ℝ :=
  ∫ ξ, ‖ξ‖^(2*1)*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))

noncomputable def nativeProduction (v : E3×ℝ→C3) (t : ℝ) : ℝ :=
  2*(∫ ξ, ‖ξ‖^(2*1)*(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re)

/-- Exact joint evolution, with the actual nonlinear pairing and viscous
palinstrophy retained. This is stronger than the corresponding ≤ gate. -/
theorem native_joint_balance {c T : ℝ} {v : E3×ℝ→C3}
    (h : SolF c T v) {t : ℝ} (ht : t∈Icc 0 T) :
    nativeDerivative c v t + viscousRate c (fun ξ => v (ξ,t))*Q 1 (fun ξ => v (ξ,t)) =
      nativeProduction v t := by
  obtain ⟨C,hC⟩ := h.pesos_slice ht 4
  rw [viscousRate_mul_Q1 (h.cont_slice ht) hC]
  unfold nativeDerivative nativeProduction
  rw [deriv_Q_eq h 1 ht]
  ring

theorem native_joint_derivative {c T : ℝ} {v : E3×ℝ→C3}
    (h : SolF c T v) {t : ℝ} (ht : t∈Icc 0 T) :
    HasDerivWithinAt (fun s => Q 1 (fun ξ => v (ξ,s)))
      (nativeDerivative c v t) (Icc 0 T) t :=
  hasDerivWithinAt_Q h 1 ht

#print axioms Q2_eq_zero_of_Q1_zero
#print axioms viscousRate_nonneg
#print axioms viscousRate_mul_Q1
#print axioms native_joint_balance
#print axioms native_joint_derivative
end ATK.NSJointEnstrophyBalance539

import ATK.RiemannHardySigns540
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential

open Complex Finset
namespace ATK.RiemannHardyPhaseError541

/-- Any log witness of the actual Gamma factor gives the same unit phase; no division
by a tiny magnitude is needed. This is valid for every branch satisfying exp L = g. -/
theorem normalized_phase_of_log {g L : ℂ} (h : Complex.exp L = g) :
    g / (‖g‖ : ℂ) = Complex.exp ((L.im:ℂ)*I) := by
  rw [←h,Complex.norm_exp,Complex.ofReal_exp]
  calc
    Complex.exp L / Complex.exp (L.re:ℂ) =
      (Complex.exp (L.re:ℂ) * Complex.exp ((L.im:ℂ)*I)) / Complex.exp (L.re:ℂ) := by
      rw [←Complex.exp_add,Complex.re_add_im]
    _ = _ := by rw [mul_comm, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

/-- Actual Hardy-Z phase form for a logarithm of the true Gammaℝ factor. -/
theorem hardy_phase {t : ℝ} {L : ℂ}
    (h : Complex.exp L = Gammaℝ (1/2+(t:ℂ)*I)) :
    hardyZ t = (riemannZeta (1/2+(t:ℂ)*I)*Complex.exp ((L.im:ℂ)*I)).re := by
  rw [ATK.RiemannHardySigns540.hardyZ_eq_normalized_gamma, mul_div_assoc,
    normalized_phase_of_log h]

/-- Certified phase error, linear in the absolute angular uncertainty. -/
theorem phase_lipschitz (θ q : ℝ) :
    ‖Complex.exp ((θ:ℂ)*I)-Complex.exp ((q:ℂ)*I)‖ ≤ |θ-q| := by
  have he : Complex.exp ((θ:ℂ)*I)-Complex.exp ((q:ℂ)*I) =
      Complex.exp ((q:ℂ)*I)*(Complex.exp (I*((θ-q:ℝ):ℂ))-1) := by
    rw [mul_sub,←Complex.exp_add,mul_one]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=θ-q))

noncomputable def phaseTaylor (q : ℝ) : ℂ :=
  ∑ m ∈ range 32, (((q:ℂ)*I)^m / m.factorial)

/-- An exact uniform rational remainder for reduced angle |q|≤4. 32 terms,
with no assumption about a numeric transcendental evaluation. -/
theorem phaseTaylor_error (q : ℝ) (hq : |q| ≤ 4) :
    ‖Complex.exp ((q:ℂ)*I)-phaseTaylor q‖ ≤ 2*4^32/(Nat.factorial 32:ℝ) := by
  have hnorm : ‖(q:ℂ)*I‖ ≤ 4 := by simpa [norm_mul,Real.norm_eq_abs] using hq
  have hsmall : ‖(q:ℂ)*I‖ / ((32:ℕ).succ:ℝ) ≤ 1/2 := by norm_num; linarith
  unfold phaseTaylor
  refine (Complex.exp_bound' (n:=32) hsmall).trans ?_
  calc
    ‖(q:ℂ)*I‖ ^ 32 / (Nat.factorial 32:ℝ) * 2 ≤ 4^32/(Nat.factorial 32:ℝ)*2 := by gcongr
    _ = _ := by ring

/-- The two independent inputs are a true ζ enclosure and a true Γ logarithm-phase
witness. Taylor evaluation and the final Hardy sign are now exact rational operations.
No bound on a target RH zero is an input. -/
theorem hardy_taylor_error {t : ℝ} {L a : ℂ} {q ε δ : ℝ}
    (hlog : Complex.exp L = Gammaℝ (1/2+(t:ℂ)*I))
    (hz : ‖riemannZeta (1/2+(t:ℂ)*I)-a‖ ≤ ε) (hθ : |L.im-q| ≤ δ) (hq : |q| ≤ 4) :
    |hardyZ t - (a*phaseTaylor q).re| ≤ ε+‖a‖*(δ+2*4^32/(Nat.factorial 32:ℝ)) := by
  let z := riemannZeta (1/2+(t:ℂ)*I)
  let u := Complex.exp ((L.im:ℂ)*I)
  let v := Complex.exp ((q:ℂ)*I)
  let p := phaseTaylor q
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have huv : ‖u-v‖ ≤ δ := (phase_lipschitz L.im q).trans hθ
  have hvp : ‖v-p‖ ≤ 2*4^32/(Nat.factorial 32:ℝ) := phaseTaylor_error q hq
  have hup : ‖u-p‖ ≤ δ+2*4^32/(Nat.factorial 32:ℝ) := by
    calc ‖u-p‖ = ‖(u-v)+(v-p)‖ := by congr 1; ring
      _ ≤ ‖u-v‖+‖v-p‖ := norm_add_le _ _
      _ ≤ _ := add_le_add huv hvp
  rw [hardy_phase hlog]
  change |(z*u).re-(a*p).re| ≤ _
  calc
    |(z*u).re-(a*p).re| = |(z*u-a*p).re| := by rw [Complex.sub_re]
    _ ≤ ‖z*u-a*p‖ := Complex.abs_re_le_norm _
    _ = ‖(z-a)*u+a*(u-p)‖ := by congr 1; ring
    _ ≤ ‖(z-a)*u‖+‖a*(u-p)‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_mul,norm_mul,hu,mul_one]; exact add_le_add hz (mul_le_mul_of_nonneg_left hup (norm_nonneg _))

end ATK.RiemannHardyPhaseError541
#print axioms ATK.RiemannHardyPhaseError541.normalized_phase_of_log
#print axioms ATK.RiemannHardyPhaseError541.hardy_phase
#print axioms ATK.RiemannHardyPhaseError541.phase_lipschitz
#print axioms ATK.RiemannHardyPhaseError541.phaseTaylor_error
#print axioms ATK.RiemannHardyPhaseError541.hardy_taylor_error

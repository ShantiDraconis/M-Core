import ATK.N6QuartetUniformConvergence

/-! Centering by a fixed complex shift preserves summability of reciprocal
squared norms. This is a transport lemma for the historical ZM multiset,
not yet a complete enumeration of its centered orbits. -/
noncomputable section
open Filter
namespace ATK.N6CenteredSummability

theorem inverse_square_shift_summable {ι : Type*} (ρ : ι → ℂ)
    (hnz : ∀ i, ρ i ≠ 0)
    (h : Summable (fun i => ‖(ρ i)⁻¹‖^2)) (c : ℂ) :
    Summable (fun i => ‖(ρ i-c)⁻¹‖^2) := by
  let B := 2*‖c‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ : 0 < (B⁻¹)^2 := by positivity
  have hev : ∀ᶠ i in cofinite, ‖(ρ i)⁻¹‖^2 < (B⁻¹)^2 :=
    h.tendsto_cofinite_zero.eventually_lt_const hδ
  have hlarge : ∀ᶠ i in cofinite, B < ‖ρ i‖ := by
    filter_upwards [hev] with i hi
    have hp : 0 < ‖ρ i‖ := norm_pos_iff.mpr (hnz i)
    by_contra! hle
    have hinv : B⁻¹ ≤ (‖ρ i‖)⁻¹ := inv_anti₀ hp hle
    have hsq : (B⁻¹)^2 ≤ (‖ρ i‖⁻¹)^2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hB.le) hinv 2
    rw [norm_inv] at hi
    linarith
  apply (h.mul_left 4).of_norm_bounded_eventually
  filter_upwards [hlarge] with i hi
  have h1 : ‖ρ i‖-‖c‖ ≤ ‖ρ i-c‖ := norm_sub_norm_le _ _
  have hp : 0 < ‖ρ i‖ := norm_pos_iff.mpr (hnz i)
  have hhalf : ‖ρ i‖/2 ≤ ‖ρ i-c‖ := by dsimp [B] at hi; linarith
  have hc : 0 < ‖ρ i-c‖ := by linarith
  have hinv := inv_anti₀ (by positivity : 0 < ‖ρ i‖/2) hhalf
  have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hinv 2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖(ρ i-c)⁻¹‖),norm_inv,norm_inv]
  calc (‖ρ i-c‖⁻¹)^2 ≤ ((‖ρ i‖/2)⁻¹)^2 := hsq
    _ = 4*(‖ρ i‖⁻¹)^2 := by rw [inv_div]; ring

/-- The rotation from ζ's critical strip to centered H₀ coordinates does not
change the norm. -/
theorem centered_rotated_summable {ι : Type*} (ρ : ι → ℂ)
    (hnz : ∀ i, ρ i ≠ 0) (h : Summable (fun i => ‖(ρ i)⁻¹‖^2)) :
    Summable (fun i => ‖((ρ i-(1/2:ℂ))*Complex.I)⁻¹‖^2) := by
  have h' := inverse_square_shift_summable ρ hnz h (1/2)
  convert h' using 1
  funext i
  simp [norm_inv,norm_mul,Complex.norm_I]

end ATK.N6CenteredSummability
#print axioms ATK.N6CenteredSummability.inverse_square_shift_summable
#print axioms ATK.N6CenteredSummability.centered_rotated_summable

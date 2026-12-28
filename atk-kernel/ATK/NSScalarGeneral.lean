import ATK.NSScalarEnergyCounterexample

/-! Scalar constraints alone are insufficient at every positive viscosity
and every positive Sobolev coefficient. This does not construct an NSE solution. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace ATK.NSScalarGeneral
open ATK.NSScalarEnergyCounterexample

def L (ν C : ℝ) : ℝ := 1 + ν^3/C^4
def Y (ν C t : ℝ) := L ν C * y t
def En (ν C t : ℝ) := ν * L ν C * E t
def Z (ν C t : ℝ) := (L ν C/ν) * z t
def St (ν C t : ℝ) := L ν C * S t

theorem L_pos {ν C : ℝ} (hn : 0 < ν) : 0 < L ν C := by
  unfold L
  have h : 0 ≤ ν^3/C^4 := by positivity
  linarith

theorem scale_bound {ν C : ℝ} (hn : 0 < ν) (hc : 0 < C) :
    ν^3 ≤ C^4 * L ν C ^ 2 := by
  have hC : 0 < C^4 := by positivity
  have h := sq_nonneg (ν^3/C^4)
  have h' : ν^3/C^4 ≤ (1+ν^3/C^4)^2 := by
    nlinarith [show 0 ≤ ν^3/C^4 by positivity]
  have hh := (mul_le_mul_of_nonneg_left h' hC.le)
  unfold L
  calc
    ν^3 = C^4*(ν^3/C^4) := by field_simp
    _ ≤ C^4 * (1 + ν^3/C^4)^2 := hh

theorem energy_identity (ν C t : ℝ) (ht : t < 1) :
    HasDerivAt (En ν C) (-2*ν*Y ν C t) t := by
  convert (scalar_energy_identity t ht).const_mul (ν * L ν C) using 1
  · unfold En
    rfl
  · unfold Y
    ring

theorem enstrophy_identity (ν C t : ℝ) (hn : 0 < ν) (ht : t < 1) :
    HasDerivAt (Y ν C) (2*(St ν C t-ν*Z ν C t)) t := by
  convert (scalar_enstrophy_identity t ht).const_mul (L ν C) using 1
  · unfold Y
    rfl
  · unfold St Z
    field_simp [hn.ne']
    <;> ring

theorem dispersion_nonneg (ν C t : ℝ) (hn : 0 < ν) (h0 : 0 ≤ t) (ht : t < 1) :
    Y ν C t ^ 2 ≤ En ν C t * Z ν C t := by
  have h := mul_le_mul_of_nonneg_left (scalar_dispersion_nonneg t h0 ht) (sq_nonneg (L ν C))
  calc
    Y ν C t ^ 2 = L ν C ^ 2 * y t ^ 2 := by unfold Y; ring
    _ ≤ L ν C ^ 2 * (E t * z t) := h
    _ = En ν C t * Z ν C t := by unfold En Z; field_simp [hn.ne']; <;> ring

theorem sobolev_bound_pow4 (ν C t : ℝ) (hn : 0 < ν) (hc : 0 < C) (ht : t < 1) :
    St ν C t ^ 4 ≤ C^4 * Y ν C t ^ 3 * Z ν C t ^ 3 := by
  have hL : 0 < L ν C := L_pos hn
  have hz : 0 ≤ z t := by unfold z; positivity [y_pos t ht]
  have hy := (y_pos t ht).le
  have hscale : 1 ≤ C^4*L ν C ^ 2 / ν^3 := by
    apply (le_div_iff₀ (by positivity : 0 < ν^3)).2
    simpa using scale_bound hn hc
  have h0 : 0 ≤ y t ^ 3 * z t ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_left (scalar_sobolev_bound t) (show 0 ≤ L ν C ^ 4 by positivity)
  calc
    St ν C t ^ 4 = L ν C ^ 4 * S t ^ 4 := by unfold St; ring
    _ ≤ L ν C ^ 4 * (y t ^ 3 * z t ^ 3) := h1
    _ ≤ (C^4*L ν C ^ 2 / ν^3) * (L ν C ^ 4 * (y t ^ 3 * z t ^ 3)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (show 0 ≤ L ν C ^ 4 * (y t ^ 3 * z t ^ 3) by positivity)
    _ = C^4 * Y ν C t ^ 3 * Z ν C t ^ 3 := by unfold Y Z; field_simp [hn.ne']; <;> ring

theorem sobolev_bound (ν C t : ℝ) (hn : 0 < ν) (hc : 0 < C) (ht : t < 1) :
    |St ν C t| ≤ C * Y ν C t ^ (3/4:ℝ) * Z ν C t ^ (3/4:ℝ) := by
  have hL : 0 < L ν C := L_pos hn
  have hy : 0 ≤ Y ν C t := by unfold Y; positivity [y_pos t ht]
  have hz : 0 ≤ Z ν C t := by unfold Z z; positivity [y_pos t ht]
  have hp : 0 ≤ C * Y ν C t ^ (3/4:ℝ) * Z ν C t ^ (3/4:ℝ) := by positivity
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) hp (by decide : (4:ℕ) ≠ 0)).1
  rw [abs_of_nonneg (show 0 ≤ St ν C t by unfold St S; positivity [y_pos t ht])]
  calc
    _ ≤ C^4*Y ν C t^3*Z ν C t^3 := sobolev_bound_pow4 ν C t hn hc ht
    _ = (C * Y ν C t ^ (3/4:ℝ) * Z ν C t ^ (3/4:ℝ))^4 := by
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hy, ← Real.rpow_mul_natCast hz]
      norm_num [Real.rpow_natCast]

theorem energy_integrable (ν C : ℝ) : IntervalIntegrable (Y ν C) volume 0 1 :=
  scalar_energy_integrable.const_mul (L ν C)

theorem energy_integral (ν C : ℝ) : (∫ t in (0:ℝ)..1, Y ν C t) = 4 * L ν C := by
  unfold Y
  rw [intervalIntegral.integral_const_mul, scalar_energy_integral]
  ring

theorem enstrophy_unbounded (ν C : ℝ) (hn : 0 < ν) (B : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ B < Y ν C t := by
  obtain ⟨t,h0,h1,hB⟩ := scalar_enstrophy_unbounded (B / L ν C)
  refine ⟨t,h0,h1,?_⟩
  unfold Y
  rw [mul_comm]
  exact (div_lt_iff₀ (L_pos hn)).1 hB

theorem dissipative_eq (ν C t : ℝ) (hn : 0 < ν) :
    (St ν C t-ν*Z ν C t)/Y ν C t = g t := by
  unfold St Z Y g
  have hL : L ν C ≠ 0 := (L_pos hn).ne'
  have hh : ν * (L ν C / ν * z t) = L ν C * z t := by field_simp [hn.ne']
  rw [hh]
  rw [← mul_sub]
  rw [mul_div_mul_left _ _ hL]

theorem spectral_eq (ν C t : ℝ) (hn : 0 < ν) (ht : t < 1) :
    max 0 (St ν C t-ν*(Z ν C t-Y ν C t^2/En ν C t))/Y ν C t = aStar t := by
  have hL : 0 < L ν C := L_pos hn
  have hE : 0 < E t := by linarith [E_ge_four t]
  have hy := y_pos t ht
  have hh : St ν C t-ν*(Z ν C t-Y ν C t^2/En ν C t) =
      L ν C * (S t-(z t-y t^2/E t)) := by
    unfold St Z Y En
    field_simp [hn.ne', hL.ne', hE.ne']
    <;> ring
  rw [hh, ← mul_zero (L ν C), ← mul_max_of_nonneg _ _ hL.le]
  unfold Y aStar
  rw [mul_div_mul_left _ _ hL.ne']

theorem dissipative_nonintegrable (ν C : ℝ) (hn : 0 < ν) :
    ¬ IntervalIntegrable (fun t => (St ν C t-ν*Z ν C t)/Y ν C t) volume 0 1 := by
  intro h
  apply scalar_dissipative_nonintegrable
  exact h.congr (fun t _ => dissipative_eq ν C t hn)

theorem spectral_nonintegrable (ν C : ℝ) (hn : 0 < ν) :
    ¬ IntervalIntegrable (fun t => max 0 (St ν C t-ν*(Z ν C t-Y ν C t ^ 2 / En ν C t))/Y ν C t) volume 0 1 := by
  intro h
  apply scalar_spectral_nonintegrable
  apply h.congr_uIoo
  intro t ht
  rw [uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  exact spectral_eq ν C t hn ht.2

theorem scalar_constraints_insufficient_all (ν C : ℝ) (hn : 0 < ν) (hc : 0 < C) :
    ∃ Y' En' Z' St' : ℝ → ℝ,
      (∀ t, 0 ≤ t → t < 1 →
        0 < En' t ∧ 0 < Y' t ∧
        HasDerivAt En' (-2*ν*Y' t) t ∧
        HasDerivAt Y' (2*(St' t-ν*Z' t)) t ∧
        Y' t^2 ≤ En' t*Z' t ∧ St' t^4 ≤ C^4*Y' t^3*Z' t^3) ∧
      IntervalIntegrable Y' volume 0 1 ∧
      (∀ B : ℝ, ∃ t, 0 ≤ t ∧ t < 1 ∧ B < Y' t) ∧
      ¬ IntervalIntegrable (fun t => (St' t-ν*Z' t)/Y' t) volume 0 1 ∧
      ¬ IntervalIntegrable (fun t => max 0 (St' t-ν*(Z' t-Y' t ^ 2 / En' t))/Y' t) volume 0 1 := by
  refine ⟨Y ν C,En ν C,Z ν C,St ν C,?_,energy_integrable ν C,enstrophy_unbounded ν C hn,dissipative_nonintegrable ν C hn,spectral_nonintegrable ν C hn⟩
  intro t h0 ht
  have hL : 0 < L ν C := L_pos hn
  have hE : 0 < E t := by linarith [E_ge_four t]
  refine ⟨?_,?_,energy_identity ν C t ht,enstrophy_identity ν C t hn ht,dispersion_nonneg ν C t hn h0 ht,sobolev_bound_pow4 ν C t hn hc ht⟩
  · unfold En; positivity
  · unfold Y; exact mul_pos hL (y_pos t ht)

end ATK.NSScalarGeneral
#print axioms ATK.NSScalarGeneral.scale_bound
#print axioms ATK.NSScalarGeneral.energy_identity
#print axioms ATK.NSScalarGeneral.enstrophy_identity
#print axioms ATK.NSScalarGeneral.dispersion_nonneg
#print axioms ATK.NSScalarGeneral.sobolev_bound_pow4
#print axioms ATK.NSScalarGeneral.energy_integrable
#print axioms ATK.NSScalarGeneral.energy_integral
#print axioms ATK.NSScalarGeneral.enstrophy_unbounded
#print axioms ATK.NSScalarGeneral.dissipative_eq
#print axioms ATK.NSScalarGeneral.spectral_eq
#print axioms ATK.NSScalarGeneral.dissipative_nonintegrable
#print axioms ATK.NSScalarGeneral.spectral_nonintegrable
#print axioms ATK.NSScalarGeneral.scalar_constraints_insufficient_all

#print axioms ATK.NSScalarGeneral.sobolev_bound

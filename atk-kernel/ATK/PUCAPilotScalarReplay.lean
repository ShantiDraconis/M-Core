import ATK.NSScalarEnergyCounterexample
namespace ATK.PUCAPilotScalarReplay
open ATK.NSScalarEnergyCounterexample

/-- Exact obligation posed by registry pilot-ns-scalar, on its original
x-domain. The scalar model is not an NSE solution. -/
theorem pilot_ns_scalar (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    let y' : ℝ := 2/x
    let E' : ℝ := 4+8*x
    let z' : ℝ := 81/(32*x^3)
    let s' : ℝ := 97/(32*x^3)
    y'^2 ≤ E'*z' ∧ s'^4 ≤ y'^3*z'^3 := by
  let t := 1-x^2
  have ht0 : 0 ≤ t := by dsimp [t]; nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
  have ht1 : t < 1 := by dsimp [t]; nlinarith [sq_pos_of_pos hx]
  have hroot : Real.sqrt (1-t) = x := by rw [show 1-t=x^2 by dsimp [t]; ring, Real.sqrt_sq hx.le]
  have hy : y t = 2/x := by unfold y; rw [hroot]
  have hE : E t = 4+8*x := by unfold E; rw [hroot]
  have hz : z t = 81/(32*x^3) := by unfold z; rw [hy]; field_simp; ring
  have hs : S t = 97/(32*x^3) := by unfold S; rw [hy]; field_simp; ring
  dsimp only
  exact ⟨by simpa [hy,hE,hz] using scalar_dispersion_nonneg t ht0 ht1,
    by simpa [hy,hz,hs] using scalar_sobolev_bound t⟩

end ATK.PUCAPilotScalarReplay
#print axioms ATK.PUCAPilotScalarReplay.pilot_ns_scalar

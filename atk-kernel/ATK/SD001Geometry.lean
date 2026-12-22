import Mathlib
namespace SD001Geometry
noncomputable def A (r : ℝ) := 1 / (1+r^2)
noncomputable def B (r : ℝ) := r^2 / (1+r^2)
noncomputable def D (r : ℝ) := r / (1+r^2)
theorem partition (r : ℝ) : A r + B r = 1 := by
  have h : 1+r^2 ≠ 0 := by positivity
  unfold A B
  field_simp
theorem energy (r : ℝ) : D r ^ 2 = A r * B r := by
  have h : 1+r^2 ≠ 0 := by positivity
  unfold A B D
  field_simp
theorem circle (r : ℝ) : (A r-B r)^2+4*D r^2=1 := by
  nlinarith [partition r, energy r, congrArg (fun x : ℝ => x^2) (partition r)]
theorem positive_complement (r : ℝ) : 0 < A r := by
  unfold A
  positivity
theorem inverse_energy (r : ℝ) : B r = r^2 * A r := by
  unfold A B
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring
theorem zero_detector (r : ℝ) : B r = 0 ↔ r = 0 := by
  have h : 1+r^2 ≠ 0 := by positivity
  simp [B, div_eq_zero_iff, h]
theorem faithful_transport {P : Prop} (r : ℝ) (h : r = 0 → P) (hz : B r = 0) : P :=
  h ((zero_detector r).mp hz)
end SD001Geometry
#print axioms SD001Geometry.partition
#print axioms SD001Geometry.energy
#print axioms SD001Geometry.circle
#print axioms SD001Geometry.positive_complement
#print axioms SD001Geometry.inverse_energy
#print axioms SD001Geometry.zero_detector
#print axioms SD001Geometry.faithful_transport

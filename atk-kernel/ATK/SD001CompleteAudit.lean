import Mathlib
import ATK.SD001PrecisionGate
import ATK.SD001Geometry
import ATK.SD001SphereTorus
import ATK.SD001TransportClaims
namespace SD001Zero

theorem vector_sum : (1+1+0+1+2+2+0+0 : Nat) = 7 := by decide
theorem vector_energy : (1^2+1^2+0^2+1^2+2^2+2^2+0^2+0^2 : Nat) = 11 := by decide
theorem transport_zero (d c : ℝ) (h : 0 ≤ d) (h' : d ≤ c * 0) : d = 0 := by linarith
theorem discrete_zero (a b : ℤ) (h : (a-b)^2 < 1) : a = b := by
  by_contra hn
  have hh : a-b ≠ 0 := sub_ne_zero.mpr hn
  have hp : 0 < (a-b)^2 := sq_pos_of_ne_zero hh
  omega
theorem symmetric_bound (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x / (1+x^2) ∧ x / (1+x^2) ≤ 1/2 := by
  have hd : 0 < 1+x^2 := by positivity
  constructor
  · exact div_nonneg hx hd.le
  · apply (div_le_iff₀ hd).2
    nlinarith [sq_nonneg (x-1)]
theorem branch_identity (x : ℝ) : (x/(1+x^2))^2 = (x^2/(1+x^2))*(1-x^2/(1+x^2)) := by
  have hd : 1+x^2 ≠ 0 := by positivity
  field_simp
  <;> ring

#print axioms vector_sum
#print axioms vector_energy
#print axioms transport_zero
#print axioms discrete_zero
#print axioms symmetric_bound
#print axioms branch_identity
end SD001Zero

namespace SD001Transport
noncomputable def B (r : ℝ) : ℝ := r^2 / (1+r^2)
theorem zero_iff (r : ℝ) : B r = 0 ↔ r = 0 := by
  have hd : 1+r^2 ≠ 0 := by positivity
  simp [B, div_eq_zero_iff, hd]
theorem inverse_bound (r e : ℝ) (he : e < 1) (h : B r ≤ e) :
    r^2 ≤ e / (1-e) := by
  have hd : 0 < 1+r^2 := by positivity
  have h' := (div_le_iff₀ hd).mp h
  apply (le_div_iff₀ (sub_pos.mpr he)).mpr
  nlinarith
theorem monotone_nonnegative (r s : ℝ) (hr : 0 ≤ r) (h : r ≤ s) :
    B r ≤ B s := by
  have hd : 0 < 1+r^2 := by positivity
  have hs : 0 < 1+s^2 := by positivity
  unfold B
  apply (div_le_div_iff₀ hd hs).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s+r by linarith)]
theorem discrete_threshold (r d : ℝ) (hr : 0 ≤ r) (hd : 0 < d)
    (gap : r ≠ 0 → d ≤ r) : r = 0 ↔ B r < B d := by
  constructor
  · intro h
    subst r
    simp [B]
    positivity
  · intro h
    by_contra hn
    exact (not_lt_of_ge (monotone_nonnegative d r hd.le (gap hn))) h
end SD001Transport
#print axioms SD001Transport.zero_iff
#print axioms SD001Transport.inverse_bound
#print axioms SD001Transport.monotone_nonnegative
#print axioms SD001Transport.discrete_threshold

-- SD001PrecisionGate: declarações em ATK/SD001PrecisionGate.lean (mesmos enunciados), importado acima
#print axioms SD001PrecisionGate.exact_half
#print axioms SD001PrecisionGate.safe_lower
#print axioms SD001PrecisionGate.safe_upper
#print axioms SD001PrecisionGate.exact_discrete
#print axioms SD001PrecisionGate.gate_sound
#print axioms SD001PrecisionGate.no_witness_from_identity

-- SD001Geometry: declarações em ATK/SD001Geometry.lean (mesmos enunciados), importado acima
#print axioms SD001Geometry.partition
#print axioms SD001Geometry.energy
#print axioms SD001Geometry.circle
#print axioms SD001Geometry.positive_complement
#print axioms SD001Geometry.inverse_energy
#print axioms SD001Geometry.zero_detector
#print axioms SD001Geometry.faithful_transport

-- SD001SphereTorus: declarações em ATK/SD001SphereTorus.lean (mesmos enunciados), importado acima
#print axioms SD001SphereTorus.sphere
#print axioms SD001SphereTorus.north
#print axioms SD001SphereTorus.torus

-- SD001TransportClaims: declarações em ATK/SD001TransportClaims.lean (mesmos enunciados), importado acima
#print axioms SD001TransportClaims.compose_obstruction
#print axioms SD001TransportClaims.exclusion
#print axioms SD001TransportClaims.normalized_injective
#print axioms SD001TransportClaims.product_bound
#print axioms SD001TransportClaims.projection_counterexample


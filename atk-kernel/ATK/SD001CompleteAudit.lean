import Mathlib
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

namespace SD001PrecisionGate
structure Representation where
  value : ℝ
  form : String
  tolerance : ℝ
  error : ℝ
  tolerance_nonneg : 0 ≤ tolerance
  error_nonneg : 0 ≤ error

theorem exact_half : (1 / 2 : ℝ) = 0.5 := by norm_num

theorem safe_lower (x y e t : ℝ) (h : |x-y| ≤ e)
    (ht : t < y-e) : t < x := by
  have hh := (abs_le.mp h).1
  linarith

theorem safe_upper (x y e t : ℝ) (h : |x-y| ≤ e)
    (ht : y+e < t) : x < t := by
  have hh := (abs_le.mp h).2
  linarith

theorem exact_discrete (x y e d : ℝ) (h : |x-y| ≤ e)
    (ht : |y|+e < d) (gap : x ≠ 0 → d ≤ |x|) : x = 0 := by
  by_contra hn
  have hh : |x| ≤ |x-y| + |y| := by
    calc
      |x| = |(x-y)+y| := by rw [sub_add_cancel]
      _ ≤ |x-y| + |y| := abs_add_le _ _
  linarith [gap hn]

theorem gate_sound (P W : Prop) (bridge : W → P) (witness : W) : P :=
  bridge witness

theorem no_witness_from_identity (P : Prop) : (P ↔ P) := Iff.rfl
end SD001PrecisionGate
#print axioms SD001PrecisionGate.exact_half
#print axioms SD001PrecisionGate.safe_lower
#print axioms SD001PrecisionGate.safe_upper
#print axioms SD001PrecisionGate.exact_discrete
#print axioms SD001PrecisionGate.gate_sound
#print axioms SD001PrecisionGate.no_witness_from_identity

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

namespace SD001SphereTorus
def q (x y : ℝ) : ℝ := 1+x^2+y^2
noncomputable def X (x y : ℝ) : ℝ := 2*x/q x y
noncomputable def Y (x y : ℝ) : ℝ := 2*y/q x y
noncomputable def Z (x y : ℝ) : ℝ := (1-x^2-y^2)/q x y
theorem sphere (x y : ℝ) : X x y ^ 2 + Y x y ^ 2 + Z x y ^ 2 = 1 := by
  have h : q x y ≠ 0 := by unfold q; positivity
  unfold X Y Z
  field_simp
  <;> unfold q
  <;> ring
theorem north : X 0 0 = 0 ∧ Y 0 0 = 0 ∧ Z 0 0 = 1 := by norm_num [X,Y,Z,q]
theorem torus (u v : ℝ) : (Real.cos u * Real.cos v)^2 + (Real.cos u * Real.sin v)^2 + (Real.sin u * Real.cos v)^2 + (Real.sin u * Real.sin v)^2 = 1 := by
  calc
    _ = (Real.sin u ^ 2 + Real.cos u ^ 2) * (Real.sin v ^ 2 + Real.cos v ^ 2) := by ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq]; norm_num
end SD001SphereTorus
#print axioms SD001SphereTorus.sphere
#print axioms SD001SphereTorus.north
#print axioms SD001SphereTorus.torus

namespace SD001TransportClaims
theorem compose_obstruction {A B C : Type*} (f : A → B) (g : B → C)
    (P : A → Prop) (Q : B → Prop) (R : C → Prop)
    (hf : ∀ a, P a ↔ Q (f a)) (hg : ∀ b, Q b ↔ R (g b)) :
    ∀ a, P a ↔ R (g (f a)) := fun a => (hf a).trans (hg (f a))
theorem exclusion {A B : Type*} (f : A → B) (P : A → Prop) (Q : B → Prop)
    (h : ∀ a, P a → Q (f a)) (z : ∀ b, ¬ Q b) : ∀ a, ¬ P a :=
  fun a ha => z (f a) (h a ha)
theorem normalized_injective (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : r^2/(1+r^2) = s^2/(1+s^2)) : r = s := by
  have h1 : 1+r^2 ≠ 0 := by positivity
  have h2 : 1+s^2 ≠ 0 := by positivity
  have hh := (div_eq_div_iff h1 h2).mp h
  have he : r^2 = s^2 := by nlinarith
  have hf : (r-s)*(r+s) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with h | h <;> linarith
theorem product_bound (a : ℝ) : a*(1-a) ≤ 1/4 := by
  nlinarith [sq_nonneg (a-1/2)]
theorem projection_counterexample : ∃ x : ℝ × ℝ, x ≠ 0 ∧ x.1 = 0 := by
  refine ⟨(0,1), ?_, rfl⟩
  intro h
  have hh := congrArg Prod.snd h
  norm_num at hh
end SD001TransportClaims
#print axioms SD001TransportClaims.compose_obstruction
#print axioms SD001TransportClaims.exclusion
#print axioms SD001TransportClaims.normalized_injective
#print axioms SD001TransportClaims.product_bound
#print axioms SD001TransportClaims.projection_counterexample


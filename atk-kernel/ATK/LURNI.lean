import Mathlib

namespace ATK.LURNI
open Filter Topology

structure ExactTail where
  principal : ℝ
  tail : ℝ

def ExactTail.value (p : ExactTail) : ℝ := p.principal + p.tail

def decompose (x t : ℝ) : ExactTail := ⟨t, x-t⟩

theorem decompose_exact (x t : ℝ) : (decompose x t).value = x := by
  unfold decompose ExactTail.value
  ring

theorem inverse_tail (x t : ℝ) (hx : x ≠ 0) (ht : t ≠ 0) :
    x⁻¹ - t⁻¹ = -(x-t)/(x*t) := by
  field_simp [hx, ht] <;> ring

theorem energy_cross (x y : ℝ) :
    (x+y)^2 = x^2+y^2+2*x*y := by ring

theorem model_energy (s n : ℝ) (hs : s^2 = 2) (hn : n ≠ 0) :
    (-s/(2*n))^2 + (7*s/(2*n))^2 + (2/n)^2 = 29/n^2 := by
  field_simp [hn] <;> nlinarith [hs]

theorem independent_compensation (x y z a b c : ℝ) :
    (x+a)^2+(y+b)^2+(z+c)^2 = 0 ↔
      a = -x ∧ b = -y ∧ c = -z := by
  constructor
  · intro h
    have hx : (x+a)^2 = 0 := by nlinarith [sq_nonneg (x+a), sq_nonneg (y+b), sq_nonneg (z+c)]
    have hy : (y+b)^2 = 0 := by nlinarith [sq_nonneg (x+a), sq_nonneg (y+b), sq_nonneg (z+c)]
    have hz : (z+c)^2 = 0 := by nlinarith [sq_nonneg (x+a), sq_nonneg (y+b), sq_nonneg (z+c)]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    ring

#print axioms decompose_exact
#print axioms inverse_tail
#print axioms energy_cross
#print axioms model_energy
#print axioms independent_compensation

/-- Preserve indexed components, tails, scales and orientation independently.
    The ambient topology is supplied by the type of the projection. -/
structure IntegralState (I X : Type*) where
  components : I → X
  tails : I → X
  scales : I → ℝ
  orientation : I → ℝ
  history : List (X → X)

def IntegralState.projection {I X : Type*} [Add X]
    (s : IntegralState I X) (i : I) : X :=
  s.components i + s.tails i

def ExactNull {I X : Type*} [Add X] [Zero X]
    (s : IntegralState I X) : Prop :=
  ∀ i, s.projection i = 0

def LimitNull {I X : Type*} [Add X] [Zero X] [TopologicalSpace X]
    (s : ℕ → IntegralState I X) : Prop :=
  ∀ i, Filter.Tendsto (fun n => (s n).projection i)
    Filter.atTop (nhds 0)

theorem exactNull_iff_compensation {I X : Type*} [AddGroup X]
    (s : IntegralState I X) :
    ExactNull s ↔ ∀ i, s.tails i = -s.components i := by
  constructor
  · intro h i
    have hi := h i
    change s.components i + s.tails i = 0 at hi
    calc
      s.tails i = -s.components i + (s.components i + s.tails i) := by simp [← add_assoc]
      _ = -s.components i := by rw [hi, add_zero]
  · intro h i
    change s.components i + s.tails i = 0
    rw [h i, add_neg_cancel]

#print axioms exactNull_iff_compensation

/-- A nonzero normalized limit forces both original operands to be
eventually nonzero. This uses the topology and totalized real division,
not a replacement of any structured zero by a small scalar. -/
theorem normalized_eventually_nonzero {A : Type*} {F : Filter A}
    (r s : A → ℝ) (v c : ℝ) (hc : c ≠ 0)
    (h : Filter.Tendsto (fun x => (r x - v) / s x) F (nhds c)) :
    (∀ᶠ x in F, s x ≠ 0) ∧ (∀ᶠ x in F, r x - v ≠ 0) := by
  have hn : ∀ᶠ x in F, (r x - v) / s x ≠ 0 := h.eventually_ne hc
  constructor
  · filter_upwards [hn] with x hx
    intro hs
    exact hx (by simp [hs])
  · filter_upwards [hn] with x hx
    intro hr
    exact hx (by simp [hr])

/-- Apply the same deduction to the original indexed integral state.
Components, tails, orientations, scales and history stay in the state. -/
theorem integral_normalized_eventually_nonzero {A I : Type*} {F : Filter A}
    (r : A → IntegralState I ℝ) (i : I) (v c : ℝ) (hc : c ≠ 0)
    (h : Filter.Tendsto (fun x => ((r x).projection i - v) / (r x).scales i) F (nhds c)) :
    (∀ᶠ x in F, (r x).scales i ≠ 0) ∧ (∀ᶠ x in F, (r x).projection i - v ≠ 0) :=
  normalized_eventually_nonzero (fun x => (r x).projection i)
    (fun x => (r x).scales i) v c hc h

#print axioms normalized_eventually_nonzero
#print axioms integral_normalized_eventually_nonzero

end ATK.LURNI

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

/-! # Duality of finite / infinitesimal / divergent scales

The two normalized real coordinates retain the branch of dominance. The
complex version uses a Hermitian denominator: unlike A*B/(A²+B²), it
has no pole at A = ±i B. A simultaneous exact null is excluded explicitly.
All statements below use the classical scalar projection of this representation.
-/
namespace ATK.LURNI
open Filter Topology

noncomputable def realBalance (a b : ℝ) : ℝ := 2*a*b/(a^2+b^2)
noncomputable def realDominance (a b : ℝ) : ℝ := (a^2-b^2)/(a^2+b^2)

theorem realMass_pos {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < a^2+b^2 := by
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg b)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero h)

theorem realBalance_swap (a b : ℝ) : realBalance b a = realBalance a b := by
  unfold realBalance
  rw [add_comm (b^2) (a^2)]
  ring

theorem realDominance_swap (a b : ℝ) : realDominance b a = -realDominance a b := by
  unfold realDominance
  rw [add_comm (b^2) (a^2), ← neg_div]
  ring

theorem real_dual_conservation {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    realBalance a b ^ 2 + realDominance a b ^ 2 = 1 := by
  unfold realBalance realDominance
  field_simp [(realMass_pos h).ne']
  <;> ring

theorem real_balance_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ realBalance a b := by
  unfold realBalance
  positivity

theorem real_dominance_nonpos_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    realDominance a b ≤ 0 ↔ a ≤ b := by
  unfold realDominance
  have hd : 0 < a^2+b^2 := realMass_pos (Or.inr hb.ne')
  constructor
  · intro h
    have hh := (div_le_iff₀ hd).mp h
    exact (sq_le_sq₀ ha hb.le).mp (by linarith)
  · intro h
    apply (div_le_iff₀ hd).mpr
    have hh := (sq_le_sq₀ ha hb.le).mpr h
    linarith

theorem real_dominance_pos_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 < realDominance a b ↔ b < a := by
  rw [← not_le, real_dominance_nonpos_iff ha hb, not_le]

theorem real_dominance_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    realDominance a b = 0 ↔ a = b := by
  unfold realDominance
  rw [div_eq_zero_iff, or_iff_left (realMass_pos (Or.inr hb.ne')).ne', sub_eq_zero]
  exact sq_eq_sq₀ ha hb.le

theorem real_ratio_reconstruct {a b : ℝ} (hb : b ≠ 0) :
    a/b = realBalance a b / (1-realDominance a b) := by
  have hd : a^2+b^2 ≠ 0 := (realMass_pos (Or.inr hb)).ne'
  have he : 1-realDominance a b = 2*b^2/(a^2+b^2) := by
    unfold realDominance
    field_simp [hd]
    <;> ring
  rw [he]
  unfold realBalance
  field_simp [hd,hb]
  <;> ring

theorem real_balance_unit_squeeze {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) :
    a ≤ realBalance a 1 ∧ realBalance a 1 ≤ 2*a := by
  have hd : 0 < a^2+1^2 := by positivity
  have hsq : a^2 ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr h1)]
  unfold realBalance
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq ha]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg ha (sq_nonneg a)]

/-- Comparing dominance to an exact reference ratio is equivalent to
comparing the ratios themselves. No upper bound on either operand is needed. -/
theorem real_ratio_ge_iff_dominance {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) :
    c ≤ a/b ↔ realDominance c 1 ≤ realDominance a b := by
  have hd : 0 < a^2+b^2 := realMass_pos (Or.inr hb.ne')
  have hcden : 0 < c^2+(1:ℝ)^2 := by positivity
  rw [le_div_iff₀ hb]
  unfold realDominance
  rw [div_le_div_iff₀ hcden hd]
  have hcb : 0 ≤ c*b := mul_nonneg hc hb.le
  constructor
  · intro h
    have hs := (sq_le_sq₀ hcb ha).mpr h
    nlinarith only [hs]
  · intro h
    apply (sq_le_sq₀ hcb ha).mp
    nlinarith only [h]

theorem real_balance_unit_limit_iff {I : Type*} {F : Filter I} [F.NeBot]
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    Tendsto (fun i => realBalance (a i) 1) F (𝓝 0) ↔ Tendsto a F (𝓝 0) := by
  constructor
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ha
      (fun i => (real_balance_unit_squeeze (ha i) (h1 i)).1)
  · intro h
    have h2 : Tendsto (fun i => 2*a i) F (𝓝 0) := by simpa using h.const_mul (2:ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun i => real_balance_nonneg (ha i) (by norm_num))
      (fun i => (real_balance_unit_squeeze (ha i) (h1 i)).2)

/-- The complex normalized product and oriented abundance. -/
noncomputable def dualMass (a b : ℂ) : ℝ := Complex.normSq a + Complex.normSq b
noncomputable def dualC (a b : ℂ) : ℂ := (a * star b) / (dualMass a b : ℂ)
noncomputable def dualD (a b : ℂ) : ℝ :=
  (Complex.normSq a - Complex.normSq b)/dualMass a b

theorem dualMass_pos {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < dualMass a b := by
  unfold dualMass
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg b)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) (Complex.normSq_pos.mpr h)

theorem dualC_swap (a b : ℂ) : dualC b a = star (dualC a b) := by
  unfold dualC dualMass
  rw [add_comm (Complex.normSq b) (Complex.normSq a)]
  simp [mul_comm]

theorem dualD_swap (a b : ℂ) : dualD b a = -dualD a b := by
  unfold dualD dualMass
  rw [add_comm (Complex.normSq b) (Complex.normSq a), ← neg_div]
  ring

theorem dual_sphere {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    4*Complex.normSq (dualC a b) + dualD a b ^ 2 = 1 := by
  have hd := (dualMass_pos h).ne'
  unfold dualC
  rw [Complex.normSq_div, Complex.normSq_mul]
  have hconj : Complex.normSq (star b) = Complex.normSq b := Complex.normSq_conj b
  rw [hconj, Complex.normSq_ofReal]
  unfold dualD
  field_simp [hd]
  unfold dualMass
  <;> ring

theorem dualC_normSq_le_quarter {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    Complex.normSq (dualC a b) ≤ 1/4 := by
  nlinarith [dual_sphere h, sq_nonneg (dualD a b)]

theorem dualC_normSq_eq_quarter_iff {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    Complex.normSq (dualC a b) = 1/4 ↔ Complex.normSq a = Complex.normSq b := by
  have hs := dual_sphere h
  constructor
  · intro he
    have hz : dualD a b = 0 := by nlinarith [hs,he]
    unfold dualD at hz
    rw [div_eq_zero_iff, or_iff_left (dualMass_pos h).ne', sub_eq_zero] at hz
    exact hz
  · intro he
    have hz : dualD a b = 0 := by simp [dualD,he]
    nlinarith [hs,hz]

theorem dualC_reconstruct {a b : ℂ} (hb : b ≠ 0) :
    a/b = 2*dualC a b / ((1-dualD a b : ℝ) : ℂ) := by
  have hm := (dualMass_pos (Or.inr hb : a ≠ 0 ∨ b ≠ 0)).ne'
  have hn := (Complex.normSq_pos.mpr hb).ne'
  have hd : (1-dualD a b) = 2*Complex.normSq b/dualMass a b := by
    unfold dualD
    field_simp [hm]
    unfold dualMass
    ring
  rw [hd]
  unfold dualC
  push_cast
  have hc : (dualMass a b : ℂ) ≠ 0 := by exact_mod_cast hm
  have hnc : (Complex.normSq b : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp [hb,hc,hnc]
  rw [← Complex.mul_conj]
  change a*(b*star b) = a*b*star b
  rw [mul_assoc]

theorem dual_pole_B {a : ℂ} (ha : a ≠ 0) :
    dualC a 0 = 0 ∧ dualD a 0 = 1 := by
  have h := (Complex.normSq_pos.mpr ha).ne'
  simp [dualC,dualD,dualMass,h]

theorem dual_pole_A {b : ℂ} (hb : b ≠ 0) :
    dualC 0 b = 0 ∧ dualD 0 b = -1 := by
  have h := (Complex.normSq_pos.mpr hb).ne'
  simp [dualC,dualD,dualMass,neg_div,h]

#print axioms realMass_pos
#print axioms realBalance_swap
#print axioms realDominance_swap
#print axioms real_dual_conservation
#print axioms real_balance_nonneg
#print axioms real_dominance_nonpos_iff
#print axioms real_dominance_pos_iff
#print axioms real_dominance_zero_iff
#print axioms real_ratio_reconstruct
#print axioms real_balance_unit_squeeze
#print axioms real_ratio_ge_iff_dominance
#print axioms real_balance_unit_limit_iff
#print axioms dualMass_pos
#print axioms dualC_swap
#print axioms dualD_swap
#print axioms dual_sphere
#print axioms dualC_normSq_le_quarter
#print axioms dualC_normSq_eq_quarter_iff
#print axioms dualC_reconstruct
#print axioms dual_pole_B
#print axioms dual_pole_A
end ATK.LURNI

namespace ATK.LURNI
open Filter Topology

/-- Equality is encoded by the upper endpoint, not magnitude alone.
The common nonzero value may have either real sign. -/
theorem real_balance_eq_one_iff {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    realBalance a b = 1 ↔ a = b := by
  have hd := (realMass_pos h).ne'
  unfold realBalance
  rw [div_eq_iff hd]
  constructor
  · intro he
    have hs : (a-b)^2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · rintro rfl
    ring

theorem realDominance_unit_exact (a : ℝ) :
    realDominance a 1 = 1 - 2/(a^2+1) := by
  unfold realDominance
  have hd : a^2+1 ≠ 0 := by positivity
  norm_num
  field_simp [hd]
  <;> ring

theorem realDominance_unit_lt_one (a : ℝ) : realDominance a 1 < 1 := by
  rw [realDominance_unit_exact]
  have hp : 0 < 2/(a^2+1) := by positivity
  linarith

/-- The north pole certifies positive divergence of the original ratio;
it is not merely vanishing symmetric balance. -/
theorem real_dominance_unit_divergence_iff {I : Type*} {F : Filter I}
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Tendsto (fun i => realDominance (a i) 1) F (𝓝 1) ↔ Tendsto a F atTop := by
  constructor
  · intro h
    apply tendsto_atTop.mpr
    intro c
    by_cases hc : 0 ≤ c
    · have hh := h.eventually (eventually_gt_nhds (realDominance_unit_lt_one c))
      filter_upwards [hh] with i hi
      have hle := (real_ratio_ge_iff_dominance (ha i) (by norm_num : (0:ℝ)<1) hc).mpr hi.le
      simpa using hle
    · exact Eventually.of_forall fun i => (le_of_lt (lt_of_not_ge hc)).trans (ha i)
  · intro h
    have hsq : Tendsto (fun i => a i ^ 2) F atTop := (tendsto_pow_atTop (n:=2) (by decide)).comp h
    have hden : Tendsto (fun i => a i^2+1) F atTop :=
      tendsto_atTop_mono (fun i => le_add_of_nonneg_right (by norm_num)) hsq
    have hi := hden.inv_tendsto_atTop
    have h2 : Tendsto (fun i => 2/(a i^2+1)) F (𝓝 0) := by
      simpa [div_eq_mul_inv] using hi.const_mul (2:ℝ)
    have hres := (tendsto_const_nhds (x := (1:ℝ))).sub h2
    simpa only [realDominance_unit_exact,sub_zero] using hres

theorem dual_sphere_coordinates {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    (2*(dualC a b).re)^2 + (2*(dualC a b).im)^2 + dualD a b ^ 2 = 1 := by
  have hs := dual_sphere h
  rw [Complex.normSq_apply] at hs
  nlinarith only [hs]

theorem dualC_norm_le_half {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ‖dualC a b‖ ≤ 1/2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm]
  nlinarith [dualC_normSq_le_quarter h]

theorem dualC_eq_zero_iff {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    dualC a b = 0 ↔ a=0 ∨ b=0 := by
  unfold dualC
  have hd : (dualMass a b : ℂ) ≠ 0 := by exact_mod_cast (dualMass_pos h).ne'
  rw [div_eq_zero_iff, or_iff_left hd, mul_eq_zero]
  simp

/-- Reflection across the critical line is a modulus comparison of the
actual pair s and 1-s, with no arithmetic assumption on s. -/
theorem reflected_norm_difference (s : ℂ) :
    Complex.normSq s - Complex.normSq (1-s) = 2*s.re-1 := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

theorem reflection_dual_mass_pos (s : ℂ) : 0 < dualMass s (1-s) := by
  apply dualMass_pos
  by_cases h : s=0
  · right
    simp [h]
  · exact Or.inl h

theorem reflection_dualD_zero_iff (s : ℂ) :
    dualD s (1-s) = 0 ↔ s.re=1/2 := by
  unfold dualD
  rw [div_eq_zero_iff,or_iff_left (reflection_dual_mass_pos s).ne',reflected_norm_difference]
  constructor <;> intro h <;> linarith

theorem reflection_dualD_pos_iff (s : ℂ) :
    0 < dualD s (1-s) ↔ 1/2 < s.re := by
  unfold dualD
  rw [div_pos_iff_of_pos_right (reflection_dual_mass_pos s),reflected_norm_difference]
  constructor <;> intro h <;> linarith

theorem reflection_product_im (s : ℂ) :
    (s*(1-s)).im = s.im*(1-2*s.re) := by
  simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

theorem reflection_product_im_zero_iff {s : ℂ} (h : s.im≠0) :
    (s*(1-s)).im=0 ↔ s.re=1/2 := by
  rw [reflection_product_im,mul_eq_zero,or_iff_right h]
  constructor <;> intro hh <;> linarith

#print axioms real_balance_eq_one_iff
#print axioms realDominance_unit_exact
#print axioms realDominance_unit_lt_one
#print axioms real_dominance_unit_divergence_iff
#print axioms dual_sphere_coordinates
#print axioms dualC_norm_le_half
#print axioms dualC_eq_zero_iff
#print axioms reflected_norm_difference
#print axioms reflection_dual_mass_pos
#print axioms reflection_dualD_zero_iff
#print axioms reflection_dualD_pos_iff
#print axioms reflection_product_im
#print axioms reflection_product_im_zero_iff
end ATK.LURNI

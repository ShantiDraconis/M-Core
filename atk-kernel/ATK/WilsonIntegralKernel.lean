import ATK.WilsonPositiveKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter Topology
open scoped BigOperators
namespace ATK.WilsonIntegralKernel

variable {X K : Type*} [MeasurableSpace X] [Fintype K]

def dotKernel (a : X → K → ℝ) (x y : X) : ℝ := ∑ k, a x k * a y k

def monomial (a : X → K → ℝ) (f : X → ℝ) {m : ℕ} (p : Fin m → K) (x : X) : ℝ :=
  f x * ∏ k, a x (p k)

theorem power_expansion (a : X → K → ℝ) (f : X → ℝ) (m : ℕ) (x y : X) :
    f x * dotKernel a x y ^ m * f y =
      ∑ p : Fin m → K, monomial a f p x * monomial a f p y := by
  unfold dotKernel monomial
  rw [Fintype.sum_pow, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.prod_mul_distrib]
  ring

theorem monomial_measurable {a : X → K → ℝ} {f : X → ℝ}
    (ha : ∀ k, Measurable (fun x => a x k)) (hf : Measurable f)
    {m : ℕ} (p : Fin m → K) : Measurable (monomial a f p) :=
  hf.mul (Finset.measurable_prod _ fun i _ => ha (p i))

theorem monomial_bound {a : X → K → ℝ} {f : X → ℝ} {B C : ℝ}
    (ha : ∀ x k, |a x k| ≤ B) (hf : ∀ x, |f x| ≤ C) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {m : ℕ} (p : Fin m → K) (x : X) : |monomial a f p x| ≤ C * B^m := by
  unfold monomial
  rw [abs_mul, Finset.abs_prod]
  have hp : (∏ i : Fin m, |a x (p i)|) ≤ ∏ _ : Fin m, B :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ha x (p i))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  exact mul_le_mul (hf x) hp (Finset.prod_nonneg fun _ _ => abs_nonneg _) hC

theorem monomial_integrable (μ : Measure X) [IsFiniteMeasure μ] {a : X → K → ℝ} {f : X → ℝ}
    (ha : ∀ k, Measurable (fun x => a x k)) (hf : Measurable f)
    {B C : ℝ} (hab : ∀ x k, |a x k| ≤ B) (hfb : ∀ x, |f x| ≤ C)
    (hB : 0 ≤ B) (hC : 0 ≤ C) {m : ℕ} (p : Fin m → K) : Integrable (monomial a f p) μ := by
  refine Integrable.of_bound (monomial_measurable ha hf p).aestronglyMeasurable (C * B^m) ?_
  exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using monomial_bound hab hfb hB hC p x

theorem power_integral_nonneg (μ : Measure X) [IsFiniteMeasure μ]
    {a : X → K → ℝ} {f : X → ℝ}
    (ha : ∀ k, Measurable (fun x => a x k)) (hf : Measurable f)
    {B C : ℝ} (hab : ∀ x k, |a x k| ≤ B) (hfb : ∀ x, |f x| ≤ C)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (m : ℕ) :
    0 ≤ ∫ z : X × X, f z.1 * dotKernel a z.1 z.2 ^ m * f z.2 ∂(μ.prod μ) := by
  have hi : ∀ p : Fin m → K, Integrable (monomial a f p) μ :=
    fun p => monomial_integrable μ ha hf hab hfb hB hC p
  have heq : (fun z : X × X => f z.1 * dotKernel a z.1 z.2 ^ m * f z.2) =
      fun z => ∑ p : Fin m → K, monomial a f p z.1 * monomial a f p z.2 := by
    funext z
    exact power_expansion a f m z.1 z.2
  rw [heq, integral_finsetSum _ (fun p _ => (hi p).mul_prod (hi p))]
  apply Finset.sum_nonneg
  intro p _
  rw [integral_prod_mul]
  exact mul_self_nonneg _


theorem dot_bound {a : X → K → ℝ} {B : ℝ} (ha : ∀ x k, |a x k| ≤ B)
    (hB : 0 ≤ B) (x y : X) : |dotKernel a x y| ≤ (Fintype.card K : ℝ) * B^2 := by
  unfold dotKernel
  calc
    |∑ k, a x k * a y k| ≤ ∑ k, |a x k * a y k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : K, B^2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, pow_two]
      exact mul_le_mul (ha x k) (ha y k) (abs_nonneg _) hB
    _ = _ := by simp

/-- Positive integral quadratic form for an exponential of a bounded real Gram kernel.
All bounded measurable tests are allowed on a probability space, not merely samples. -/
theorem exp_integral_nonneg (μ : Measure X) [IsProbabilityMeasure μ]
    {a : X → K → ℝ} {f : X → ℝ}
    (ha : ∀ k, Measurable (fun x => a x k)) (hf : Measurable f)
    {B C : ℝ} (hab : ∀ x k, |a x k| ≤ B) (hfb : ∀ x, |f x| ≤ C)
    (hB : 0 ≤ B) (hC : 0 ≤ C) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ ∫ z : X × X, f z.1 * Real.exp (β * dotKernel a z.1 z.2) * f z.2 ∂(μ.prod μ) := by
  let R : ℝ := β * ((Fintype.card K : ℝ) * B^2)
  let D : ℕ → ℝ := fun k => C^2 * (R^k / (k.factorial : ℝ))
  let F : ℕ → X × X → ℝ := fun k z =>
    f z.1 * ((β * dotKernel a z.1 z.2)^k / (k.factorial : ℝ)) * f z.2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hD : ∀ k, 0 ≤ D k := fun k => by dsimp [D]; positivity
  have hm : Measurable (fun z : X × X => dotKernel a z.1 z.2) :=
    Finset.measurable_sum _ (fun k _ => (ha k).comp measurable_fst |>.mul ((ha k).comp measurable_snd))
  have hmF (k : ℕ) : Measurable (F k) := by
    dsimp [F]
    fun_prop
  have hbound (k : ℕ) (z : X × X) : ‖F k z‖ ≤ D k := by
    have hdot : |β * dotKernel a z.1 z.2| ≤ R := by
      rw [abs_mul, abs_of_nonneg hβ]
      exact mul_le_mul_of_nonneg_left (dot_bound hab hB _ _) hβ
    have hk : |(β * dotKernel a z.1 z.2)^k / (k.factorial : ℝ)| ≤ R^k / (k.factorial : ℝ) := by
      rw [abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ))]
      gcongr
    dsimp [F, D]
    rw [abs_mul, abs_mul]
    calc
      |f z.1| * |(β * dotKernel a z.1 z.2)^k / (k.factorial : ℝ)| * |f z.2|
          ≤ C * (R^k / (k.factorial : ℝ)) * C :=
            mul_le_mul (mul_le_mul (hfb _) hk (abs_nonneg _) hC) (hfb _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hi (k : ℕ) : Integrable (F k) (μ.prod μ) :=
    Integrable.of_bound (hmF k).aestronglyMeasurable (D k) (ae_of_all _ (hbound k))
  have hsumD : Summable D := by
    dsimp [D]
    exact (NormedSpace.expSeries_div_hasSum_exp R).summable.mul_left _
  have hsum : Summable (fun k => ∫ z, ‖F k z‖ ∂(μ.prod μ)) := by
    apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) _ hsumD
    intro k
    calc
      (∫ z, ‖F k z‖ ∂(μ.prod μ)) ≤ ∫ _ : X × X, D k ∂(μ.prod μ) :=
        integral_mono (hi k).norm (integrable_const _) (hbound k)
      _ = D k := by simp
  have hpoint (z : X × X) : (∑' k, F k z) = f z.1 * Real.exp (β * dotKernel a z.1 z.2) * f z.2 := by
    rw [Real.exp_eq_exp_ℝ]
    exact (((NormedSpace.expSeries_div_hasSum_exp (β * dotKernel a z.1 z.2)).mul_left (f z.1)).mul_right (f z.2)).tsum_eq
  have hE := integral_tsum_of_summable_integral_norm hi hsum
  simp only [hpoint] at hE
  rw [← hE]
  apply tsum_nonneg
  intro k
  have hp := power_integral_nonneg μ ha hf hab hfb hB hC k
  have heq : F k = fun z => (β^k / (k.factorial : ℝ)) *
      (f z.1 * dotKernel a z.1 z.2 ^ k * f z.2) := by
    funext z
    simp only [F, mul_pow]
    ring
  rw [heq, integral_const_mul]
  exact mul_nonneg (by positivity) hp


section ActualSU
open ATK.SpecialUnitaryWilsonProducer ATK.WilsonPositiveKernel
variable {N : Type*} [Fintype N] [DecidableEq N]

noncomputable local instance suMeasurable : MeasurableSpace (SU N) := borel _
local instance suBorel : BorelSpace (SU N) := ⟨rfl⟩

def suFeature (U : SU N) (k : N × N × Bool) : ℝ :=
  if k.2.2 then (U.val k.1 k.2.1).re else (U.val k.1 k.2.1).im

theorem suFeature_measurable (k : N × N × Bool) :
    Measurable (fun U : SU N => suFeature U k) := by
  have h : Continuous fun U : SU N => U.val k.1 k.2.1 :=
    (continuous_apply k.2.1).comp ((continuous_apply k.1).comp continuous_subtype_val)
  unfold suFeature
  split_ifs
  · exact (Complex.continuous_re.comp h).measurable
  · exact (Complex.continuous_im.comp h).measurable

theorem suFeature_abs_le (U : SU N) (k : N × N × Bool) : |suFeature U k| ≤ 1 := by
  have h := entry_norm_bound_of_unitary U.prop.1 k.1 k.2.1
  unfold suFeature
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans h
  · exact (Complex.abs_im_le_norm _).trans h

theorem actual_su_dot_kernel (U V : SU N) :
    dotKernel suFeature U V = suTrace (U * V⁻¹) := by
  change _ = ATK.BaseRedeCalibre.reTr (toUnitary (U * V⁻¹))
  rw [show toUnitary (U * V⁻¹) = toUnitary U * (toUnitary V)⁻¹ by rfl, trace_pair_gram]
  simp [dotKernel, suFeature, Fintype.sum_prod_type, Fintype.sum_bool, toUnitary, add_comm]

/-- Genuine Haar-integrated single crossing form for every bounded measurable real test. -/
theorem actual_su_integral_nonneg {f : SU N → ℝ} (hf : Measurable f)
    {C : ℝ} (hfb : ∀ U, |f U| ≤ C) (hC : 0 ≤ C) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ ∫ z : SU N × SU N, f z.1 * Real.exp (β * suTrace (z.1 * z.2⁻¹)) * f z.2
      ∂((suHaar (N := N)).prod suHaar) := by
  letI := suHaar_probability (N := N)
  have h := exp_integral_nonneg suHaar suFeature_measurable hf suFeature_abs_le hfb
    zero_le_one hC hβ
  simpa only [actual_su_dot_kernel] using h

/-- Product of arbitrarily many crossing Wilson kernels: the integral form for
any probability base and all bounded measurable real tests. The local group
maps are explicit; no reflection geometry is silently assumed. -/
theorem multi_crossing_integral_nonneg {Y P : Type*} [MeasurableSpace Y] [Fintype P]
    (μ : Measure Y) [IsProbabilityMeasure μ] (g : P → Y → SU N)
    (hg : ∀ p, Measurable (g p)) (β : P → ℝ) (hβ : ∀ p, 0 ≤ β p)
    {f : Y → ℝ} (hf : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C) (hC : 0 ≤ C) :
    0 ≤ ∫ z : Y × Y, f z.1 *
      Real.exp (∑ p, β p * suTrace (g p z.1 * (g p z.2)⁻¹)) * f z.2 ∂(μ.prod μ) := by
  let B := Real.sqrt (∑ p, β p)
  let a : Y → P × (N × N × Bool) → ℝ := fun x k =>
    Real.sqrt (β k.1) * suFeature (g k.1 x) k.2
  have ha : ∀ k, Measurable (fun x => a x k) := fun k =>
    measurable_const.mul ((suFeature_measurable k.2).comp (hg k.1))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hb : ∀ x k, |a x k| ≤ B := by
    intro x k
    dsimp [a, B]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt (β k.1) * |suFeature (g k.1 x) k.2| ≤ Real.sqrt (β k.1) * 1 :=
        mul_le_mul_of_nonneg_left (suFeature_abs_le _ _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (β k.1) := mul_one _
      _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => hβ i) (Finset.mem_univ k.1))
  have he (x y : Y) : dotKernel a x y = ∑ p, β p * suTrace (g p x * (g p y)⁻¹) := by
    unfold dotKernel
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [← actual_su_dot_kernel]
    simp only [dotKernel, a, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    calc
      Real.sqrt (β p) * suFeature (g p x) k *
        (Real.sqrt (β p) * suFeature (g p y) k) =
          (Real.sqrt (β p))^2 * (suFeature (g p x) k * suFeature (g p y) k) := by ring
      _ = _ := by rw [Real.sq_sqrt (hβ p)]
  have h := exp_integral_nonneg μ ha hf hb hfb hB hC (β := 1) (by norm_num)
  simpa only [one_mul, he] using h


/-- Reflection-form producer once the actual cut action is decomposed into
two matching half actions and cross-boundary Wilson factors. -/
theorem factorized_reflection_form {Y P : Type*} [MeasurableSpace Y] [Fintype P]
    (μ : Measure Y) [IsProbabilityMeasure μ] (g : P → Y → SU N)
    (hg : ∀ p, Measurable (g p)) (β : P → ℝ) (hβ : ∀ p, 0 ≤ β p)
    {A f : Y → ℝ} (hA : Measurable A) (hf : Measurable f)
    {D C : ℝ} (hAb : ∀ x, |A x| ≤ D) (hfb : ∀ x, |f x| ≤ C) (hC : 0 ≤ C) :
    0 ≤ ∫ z : Y × Y, f z.1 * f z.2 *
      Real.exp (-A z.1 - A z.2 + ∑ p, β p * suTrace (g p z.1 * (g p z.2)⁻¹))
      ∂(μ.prod μ) := by
  let F : Y → ℝ := fun x => f x * Real.exp (-A x)
  have hm : Measurable F := hf.mul (Real.measurable_exp.comp hA.neg)
  have hb : ∀ x, |F x| ≤ C * Real.exp D := by
    intro x
    dsimp [F]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul (hfb x) _ (Real.exp_nonneg _) hC
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hAb x))
  have h := multi_crossing_integral_nonneg μ g hg β hβ hm hb (by positivity)
  have he : (fun z : Y × Y => f z.1 * f z.2 *
      Real.exp (-A z.1 - A z.2 + ∑ p, β p * suTrace (g p z.1 * (g p z.2)⁻¹))) =
      fun z => F z.1 * Real.exp (∑ p, β p * suTrace (g p z.1 * (g p z.2)⁻¹)) * F z.2 := by
    funext z
    rw [Real.exp_add, sub_eq_add_neg, Real.exp_add]
    dsimp [F]
    ring
  rw [he]
  exact h

/-- Changing variables to the physical action is allowed only with the exact
split equality supplied; the conditional transport is not a proof of the split. -/
theorem reflection_of_exact_action_split {Y P : Type*} [MeasurableSpace Y] [Fintype P]
    (μ : Measure Y) [IsProbabilityMeasure μ] (g : P → Y → SU N)
    (hg : ∀ p, Measurable (g p)) (β : P → ℝ) (hβ : ∀ p, 0 ≤ β p)
    {A f : Y → ℝ} (hA : Measurable A) (hf : Measurable f)
    {D C : ℝ} (hAb : ∀ x, |A x| ≤ D) (hfb : ∀ x, |f x| ≤ C) (hC : 0 ≤ C)
    (S : Y × Y → ℝ)
    (hsplit : ∀ x y, S (x,y) = A x + A y - ∑ p, β p * suTrace (g p x * (g p y)⁻¹)) :
    0 ≤ ∫ z : Y × Y, f z.1 * f z.2 * Real.exp (-S z) ∂(μ.prod μ) := by
  have h := factorized_reflection_form μ g hg β hβ hA hf hAb hfb hC
  have he : (fun z : Y × Y => f z.1 * f z.2 * Real.exp (-S z)) =
      fun z => f z.1 * f z.2 *
      Real.exp (-A z.1 - A z.2 + ∑ p, β p * suTrace (g p z.1 * (g p z.2)⁻¹)) := by
    funext z
    rw [show S z = S (z.1,z.2) by rfl, hsplit]
    congr 2
    ring
  rw [he]
  exact h

end ActualSU

#print axioms power_expansion
#print axioms monomial_measurable
#print axioms monomial_bound
#print axioms monomial_integrable
#print axioms power_integral_nonneg
#print axioms dot_bound
#print axioms exp_integral_nonneg
#print axioms suFeature_measurable
#print axioms suFeature_abs_le
#print axioms actual_su_dot_kernel
#print axioms actual_su_integral_nonneg
#print axioms multi_crossing_integral_nonneg
#print axioms factorized_reflection_form
#print axioms reflection_of_exact_action_split
end ATK.WilsonIntegralKernel

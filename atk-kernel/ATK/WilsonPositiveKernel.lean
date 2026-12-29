import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import ATK.SpecialUnitaryWilsonProducer

open Matrix
open scoped Matrix
namespace ATK.WilsonPositiveKernel

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def gram (a : ι → κ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ k, a i k * a j k

theorem gram_psd (a : ι → κ → ℝ) : (gram a).PosSemidef := by
  let B : Matrix ι κ ℝ := Matrix.of a
  have h := Matrix.posSemidef_self_mul_conjTranspose B
  have e : B * Bᴴ = gram a := by
    ext i j
    simp [B, gram, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rwa [e] at h

def entryPow (M : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => M i j ^ k

theorem entryPow_psd {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (k : ℕ) :
    (entryPow M k).PosSemidef := by
  induction k with
  | zero =>
    have h := gram_psd (fun _ : ι => fun _ : Unit => (1 : ℝ))
    have e : entryPow M 0 = gram (fun _ : ι => fun _ : Unit => (1 : ℝ)) := by
      ext i j
      simp [entryPow, gram]
    rw [e]
    exact h
  | succ k ih =>
    have h := hM.hadamard ih
    have e : M ⊙ entryPow M k = entryPow M (k+1) := by
      ext i j
      simp [entryPow, Matrix.hadamard_apply, pow_succ, mul_comm]
    rwa [e] at h

theorem quadratic_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * M i j * c j := by
  have h := hM.dotProduct_mulVec_nonneg c
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h

theorem exp_kernel_quadratic_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {β : ℝ} (hβ : 0 ≤ β) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * Real.exp (β * M i j) * c j := by
  have hs : ∀ i j : ι, HasSum
      (fun k : ℕ => c i * ((β * M i j)^k / (k.factorial : ℝ)) * c j)
      (c i * Real.exp (β * M i j) * c j) := by
    intro i j
    rw [Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.expSeries_div_hasSum_exp (β * M i j)).mul_left (c i)).mul_right (c j)
  have hall : HasSum (fun k : ℕ => ∑ i, ∑ j,
      c i * ((β * M i j)^k / (k.factorial : ℝ)) * c j)
      (∑ i, ∑ j, c i * Real.exp (β * M i j) * c j) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => hs i j))
  rw [← hall.tsum_eq]
  apply tsum_nonneg
  intro k
  have h : 0 ≤ ∑ i, ∑ j, c i * (entryPow M k) i j * c j :=
    quadratic_nonneg (entryPow_psd hM k) c
  have heq : (∑ i, ∑ j, c i * ((β * M i j)^k / (k.factorial : ℝ)) * c j) =
      (β^k / (k.factorial : ℝ)) * (∑ i, ∑ j, c i * (entryPow M k) i j * c j) := by
    simp only [entryPow, Matrix.of_apply, mul_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  exact mul_nonneg (by positivity) h

variable {N : Type*} [Fintype N] [DecidableEq N]
open ATK.BaseRedeCalibre ATK.SpecialUnitaryWilsonProducer

theorem trace_pair_gram (g h : Matrix.unitaryGroup N ℂ) :
    reTr (g * h⁻¹) = ∑ i : N, ∑ j : N,
      ((g.val i j).re * (h.val i j).re + (g.val i j).im * (h.val i j).im) := by
  unfold reTr Matrix.trace
  change (∑ i : N, (g.val * star h.val) i i).re = _
  simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]

theorem trace_kernel_psd (g : ι → Matrix.unitaryGroup N ℂ) :
    (Matrix.of fun i j => reTr (g i * (g j)⁻¹)).PosSemidef := by
  let a : ι → N × N → ℝ := fun i k => ((g i).val k.1 k.2).re
  let b : ι → N × N → ℝ := fun i k => ((g i).val k.1 k.2).im
  have h := (gram_psd a).add (gram_psd b)
  have heq : gram a + gram b = Matrix.of (fun i j => reTr (g i * (g j)⁻¹)) := by
    ext i j
    rw [Matrix.add_apply, Matrix.of_apply, trace_pair_gram]
    simp only [gram, Matrix.of_apply, a, b, Fintype.sum_prod_type, Finset.sum_add_distrib]
  rwa [heq] at h

theorem actual_unitary_wilson_kernel_nonneg (g : ι → Matrix.unitaryGroup N ℂ)
    {β : ℝ} (hβ : 0 ≤ β) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * Real.exp (β * reTr (g i * (g j)⁻¹)) * c j :=
  exp_kernel_quadratic_nonneg (trace_kernel_psd g) hβ c

theorem actual_su_wilson_kernel_nonneg (g : ι → SU N)
    {β : ℝ} (hβ : 0 ≤ β) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * Real.exp (β * suTrace (g i * (g j)⁻¹)) * c j := by
  have h := actual_unitary_wilson_kernel_nonneg (fun i => toUnitary (g i)) hβ c
  exact h


/-- The nonnegative form also holds for arbitrary complex coefficients. -/
theorem complex_su_kernel_nonneg (g : ι → SU N) {β : ℝ} (hβ : 0 ≤ β)
    (c : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, (star (c i)) * (↑(Real.exp (β * suTrace (g i * (g j)⁻¹))) : ℂ) * c j).re := by
  have h₁ := actual_su_wilson_kernel_nonneg g hβ (fun i => (c i).re)
  have h₂ := actual_su_wilson_kernel_nonneg g hβ (fun i => (c i).im)
  have heq : (∑ i, ∑ j, (star (c i)) * (↑(Real.exp (β * suTrace (g i * (g j)⁻¹))) : ℂ) * c j).re =
      (∑ i, ∑ j, (c i).re * Real.exp (β * suTrace (g i * (g j)⁻¹)) * (c j).re) +
      (∑ i, ∑ j, (c i).im * Real.exp (β * suTrace (g i * (g j)⁻¹)) * (c j).im) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, zero_mul, add_zero, zero_add, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]
  rw [heq]
  exact add_nonneg h₁ h₂

theorem su_trace_kernel_psd (g : ι → SU N) :
    (Matrix.of fun i j => suTrace (g i * (g j)⁻¹)).PosSemidef :=
  trace_kernel_psd (fun i => toUnitary (g i))

/-- All finite families of crossing factors, with independently nonnegative couplings. -/
theorem multi_crossing_kernel_psd {P : Type*} [Fintype P] (g : P → ι → SU N)
    (β : P → ℝ) (hβ : ∀ p, 0 ≤ β p) :
    (Matrix.of fun i j => ∑ p, β p * suTrace (g p i * (g p j)⁻¹)).PosSemidef := by
  have h : (∑ p : P, β p • (Matrix.of fun i j => suTrace (g p i * (g p j)⁻¹))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun p _ => (su_trace_kernel_psd (g p)).smul (hβ p)
  convert h using 1
  ext i j
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem multi_crossing_positive {P : Type*} [Fintype P] (g : P → ι → SU N)
    (β : P → ℝ) (hβ : ∀ p, 0 ≤ β p) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * Real.exp (∑ p, β p * suTrace (g p i * (g p j)⁻¹)) * c j := by
  simpa using exp_kernel_quadratic_nonneg (multi_crossing_kernel_psd g β hβ)
    (β := 1) (by norm_num) c

#print axioms gram_psd
#print axioms entryPow_psd
#print axioms quadratic_nonneg
#print axioms exp_kernel_quadratic_nonneg
#print axioms trace_pair_gram
#print axioms trace_kernel_psd
#print axioms actual_unitary_wilson_kernel_nonneg
#print axioms actual_su_wilson_kernel_nonneg
#print axioms complex_su_kernel_nonneg
#print axioms su_trace_kernel_psd
#print axioms multi_crossing_kernel_psd
#print axioms multi_crossing_positive
end ATK.WilsonPositiveKernel

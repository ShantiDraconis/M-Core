import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Real normalized finite factors for the centered Hadamard approximants
required by N6. The finite algebra and strip bound are unconditional;
local uniform convergence to H₀ is NOT asserted in this module. -/
open Polynomial Complex
open scoped BigOperators
namespace ATK.N6FiniteFactors

noncomputable def pair (ρ : ℂ) : ℝ[X] :=
  1 - C (2 * (ρ⁻¹).re) * X + C (Complex.normSq (ρ⁻¹)) * X^2

theorem pair_eval (ρ z : ℂ) :
    ((pair ρ).map (algebraMap ℝ ℂ)).eval z =
      (1 - z * ρ⁻¹) * (1 - z * (starRingEnd ℂ) (ρ⁻¹)) := by
  have ha : ((2 * (ρ⁻¹).re : ℝ) : ℂ) =
      ρ⁻¹ + (starRingEnd ℂ) (ρ⁻¹) := by
    apply Complex.ext <;> simp <;> ring
  have hb := Complex.mul_conj (ρ⁻¹)
  simp only [pair, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  change 1 - ((2 * (ρ⁻¹).re : ℝ) : ℂ) * z +
    (Complex.normSq (ρ⁻¹) : ℂ) * z^2 = _
  rw [ha, ← hb]
  ring

theorem pair_eval_zero (ρ : ℂ) :
    ((pair ρ).map (algebraMap ℝ ℂ)).eval 0 = 1 := by
  rw [pair_eval]; simp

theorem pair_ne_zero (ρ : ℂ) : pair ρ ≠ 0 := by
  intro h
  have := pair_eval_zero ρ
  rw [h] at this
  simp at this

theorem pair_zero_iff {ρ z : ℂ} (hρ : ρ ≠ 0) :
    ((pair ρ).map (algebraMap ℝ ℂ)).eval z = 0 ↔
      z = ρ ∨ z = (starRingEnd ℂ) ρ := by
  rw [pair_eval, mul_eq_zero]
  have hconj : (starRingEnd ℂ) ρ ≠ 0 := by
    exact (map_ne_zero (starRingEnd ℂ)).2 hρ
  rw [map_inv₀]
  constructor
  · rintro (h | h)
    · left
      field_simp at h
      apply Eq.symm
      apply sub_eq_zero.mp
      simpa using h
    · right
      field_simp at h
      apply Eq.symm
      apply sub_eq_zero.mp
      simpa using h
  · rintro (rfl | rfl)
    · left; simp [hρ]
    · right; simp [hconj]

theorem pair_strip {ρ z : ℂ} (hρ : ρ ≠ 0) (hstrip : ρ.im^2 ≤ 1/4)
    (hz : ((pair ρ).map (algebraMap ℝ ℂ)).eval z = 0) :
    z.im^2 ≤ 1/4 := by
  rcases (pair_zero_iff hρ).mp hz with rfl | rfl
  · exact hstrip
  · rw [Complex.conj_im, neg_sq]
    exact hstrip

/-- Even real quartet factor for an orbit under reflection and conjugation.
Repeated roots can occur in a degenerate orbit; multiplicities must be
accounted for separately when constructing the actual Hadamard product. -/
noncomputable def quartet (ρ : ℂ) : ℝ[X] := pair ρ * pair (-ρ)

theorem quartet_eval_zero (ρ : ℂ) :
    ((quartet ρ).map (algebraMap ℝ ℂ)).eval 0 = 1 := by
  rw [quartet, Polynomial.map_mul, Polynomial.eval_mul, pair_eval_zero, pair_eval_zero, mul_one]

theorem quartet_strip {ρ z : ℂ} (hρ : ρ ≠ 0) (hstrip : ρ.im^2 ≤ 1/4)
    (hz : ((quartet ρ).map (algebraMap ℝ ℂ)).eval z = 0) :
    z.im^2 ≤ 1/4 := by
  simp only [quartet, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hz
  rcases hz with h | h
  · exact pair_strip hρ hstrip h
  · apply pair_strip (neg_ne_zero.mpr hρ) _ h
    simpa only [Complex.neg_im, neg_sq] using hstrip

/-- Finite real normalized product; its complex roots stay in the strip. -/
noncomputable def finiteQuartets {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) : ℝ[X] :=
  ∏ i ∈ s, quartet (ρ i)

theorem finiteQuartets_eval_zero {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) :
    ((finiteQuartets s ρ).map (algebraMap ℝ ℂ)).eval 0 = 1 := by
  rw [finiteQuartets, Polynomial.map_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_one fun i _ => quartet_eval_zero (ρ i)

theorem finiteQuartets_ne_zero {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) :
    finiteQuartets s ρ ≠ 0 := by
  intro h
  have := finiteQuartets_eval_zero s ρ
  rw [h] at this
  simp at this

theorem finiteQuartets_roots {ι : Type*} (s : Finset ι) (ρ : ι → ℂ)
    (hρ : ∀ i ∈ s, ρ i ≠ 0) (hstrip : ∀ i ∈ s, (ρ i).im^2 ≤ 1/4)
    {z : ℂ} (hz : z ∈ ((finiteQuartets s ρ).map (algebraMap ℝ ℂ)).roots) :
    z.im^2 ≤ 1/4 := by
  have hp : (finiteQuartets s ρ).map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h
    have hh := finiteQuartets_eval_zero s ρ
    rw [h] at hh
    simp at hh
  have he : ((finiteQuartets s ρ).map (algebraMap ℝ ℂ)).eval z = 0 :=
    (Polynomial.mem_roots hp).mp hz
  rw [finiteQuartets, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at he
  obtain ⟨i, hi, hz⟩ := he
  exact quartet_strip (hρ i hi) (hstrip i hi) hz

/-- A real factor for a two-element orbit `{ρ, -ρ}` on either axis.
Unlike the quartet, this does not double count the two roots. -/
noncomputable def axisPair (ρ : ℂ) : ℝ[X] :=
  1 - C ((ρ⁻¹ ^ 2 : ℂ).re) * X^2

theorem axisPair_eval (ρ z : ℂ) (h : (ρ⁻¹ ^ 2 : ℂ).im = 0) :
    ((axisPair ρ).map (algebraMap ℝ ℂ)).eval z =
      (1 - z * ρ⁻¹) * (1 + z * ρ⁻¹) := by
  have hh : (((ρ⁻¹ ^ 2 : ℂ).re : ℝ) : ℂ) = ρ⁻¹ ^ 2 := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · exact (Complex.ofReal_im _).trans h.symm
  simp only [axisPair, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  change 1 - (((ρ⁻¹ ^ 2 : ℂ).re : ℝ) : ℂ) * z^2 = _
  rw [hh]
  ring

theorem axisPair_zero_iff {ρ z : ℂ} (hρ : ρ ≠ 0)
    (h : (ρ⁻¹ ^ 2 : ℂ).im = 0) :
    ((axisPair ρ).map (algebraMap ℝ ℂ)).eval z = 0 ↔ z = ρ ∨ z = -ρ := by
  rw [axisPair_eval ρ z h, mul_eq_zero]
  constructor
  · rintro (hz | hz)
    · left
      have hz' : z * ρ⁻¹ = 1 := by linear_combination -hz
      calc
        z = z * ρ⁻¹ * ρ := by rw [mul_assoc, inv_mul_cancel₀ hρ, mul_one]
        _ = ρ := by rw [hz', one_mul]
    · right
      have hz' : z * ρ⁻¹ = -1 := by linear_combination hz
      calc
        z = z * ρ⁻¹ * ρ := by rw [mul_assoc, inv_mul_cancel₀ hρ, mul_one]
        _ = -ρ := by rw [hz', neg_one_mul]
  · rintro (rfl | rfl)
    · left
      rw [mul_inv_cancel₀ hρ, sub_self]
    · right
      rw [neg_mul, mul_inv_cancel₀ hρ, add_neg_cancel]

theorem axisSq_real {ρ : ℂ} (haxis : ρ.re = 0 ∨ ρ.im = 0) :
    (ρ⁻¹ ^ 2 : ℂ).im = 0 := by
  rcases haxis with h | h
  · rw [pow_two, Complex.mul_im, Complex.inv_re, h, zero_div, zero_mul, mul_zero, add_zero]
  · rw [pow_two, Complex.mul_im, Complex.inv_im, h, neg_zero, zero_div, mul_zero, zero_mul, add_zero]

theorem axisPair_strip {ρ z : ℂ} (hρ : ρ ≠ 0)
    (haxis : ρ.re = 0 ∨ ρ.im = 0) (hstrip : ρ.im ^ 2 ≤ 1/4)
    (hz : ((axisPair ρ).map (algebraMap ℝ ℂ)).eval z = 0) :
    z.im ^ 2 ≤ 1/4 := by
  rcases (axisPair_zero_iff hρ (axisSq_real haxis)).mp hz with rfl | rfl
  · exact hstrip
  · simpa only [Complex.neg_im, neg_sq] using hstrip

end ATK.N6FiniteFactors

#print axioms ATK.N6FiniteFactors.pair_eval
#print axioms ATK.N6FiniteFactors.pair_zero_iff
#print axioms ATK.N6FiniteFactors.finiteQuartets_ne_zero
#print axioms ATK.N6FiniteFactors.finiteQuartets_roots

#print axioms ATK.N6FiniteFactors.axisPair_eval
#print axioms ATK.N6FiniteFactors.axisPair_zero_iff

#print axioms ATK.N6FiniteFactors.axisSq_real
#print axioms ATK.N6FiniteFactors.axisPair_strip

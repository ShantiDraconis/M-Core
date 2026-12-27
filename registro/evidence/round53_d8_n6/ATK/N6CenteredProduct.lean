import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Data.Finset.Sigma

/-!
Finite centered Hadamard products, indexed by individual copies of zeros.
No quartet partition is needed: stable finite sets preserve multiplicities
automatically, including fixed points of conjugation.
-/
open Polynomial Complex
open scoped BigOperators
namespace ATK.N6CenteredProduct

variable {ι : Type*}

noncomputable def cprod (s : Finset ι) (r : ι → ℂ) : ℂ[X] :=
  ∏ i ∈ s, (1 - C (r i)⁻¹ * X)

theorem cprod_eval (s : Finset ι) (r : ι → ℂ) (z : ℂ) :
    (cprod s r).eval z = ∏ i ∈ s, (1 - (r i)⁻¹ * z) := by
  rw [cprod, Polynomial.eval_prod]
  simp

theorem cprod_eval_zero (s : Finset ι) (r : ι → ℂ) :
    (cprod s r).eval 0 = 1 := by simp [cprod_eval]

theorem cprod_ne_zero (s : Finset ι) (r : ι → ℂ) : cprod s r ≠ 0 := by
  intro h
  have h₀ := cprod_eval_zero s r
  rw [h] at h₀
  simp at h₀

/-- A permutation of the indices implementing conjugation acts on every copy
separately; no extra copies are inserted for real zeros. -/
theorem cprod_conj (s : Finset ι) (r : ι → ℂ) (e : ι ≃ ι)
    (hs : ∀ i, i ∈ s ↔ e i ∈ s)
    (hr : ∀ i, r (e i) = (starRingEnd ℂ) (r i)) :
    (cprod s r).map (starRingEnd ℂ) = cprod s r := by
  rw [cprod, Polynomial.map_prod]
  exact Finset.prod_equiv e hs (fun i _ => by
    simp [hr, map_inv₀])

theorem cprod_even (s : Finset ι) (r : ι → ℂ) (e : ι ≃ ι)
    (hs : ∀ i, i ∈ s ↔ e i ∈ s)
    (hr : ∀ i, r (e i) = -r i) (z : ℂ) :
    (cprod s r).eval (-z) = (cprod s r).eval z := by
  rw [cprod_eval, cprod_eval]
  exact Finset.prod_equiv e hs (fun i _ => by simp [hr])

noncomputable def realPolynomial (p : ℂ[X]) : ℝ[X] :=
  p.sum fun n a => monomial n a.re

theorem coeff_realPolynomial (p : ℂ[X]) (n : ℕ) :
    (realPolynomial p).coeff n = (p.coeff n).re := by
  rw [realPolynomial, Polynomial.coeff_sum, Polynomial.sum_def]
  simp only [Polynomial.coeff_monomial]
  by_cases h : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hn
      exact (hn h).elim
  · have hz : p.coeff n = 0 := by
      exact by simpa using h
    rw [hz, Complex.zero_re]
    exact Finset.sum_eq_zero fun i hi => by
      have hn : i ≠ n := fun he => h (he ▸ hi)
      simp [hn]

theorem realPolynomial_map {p : ℂ[X]} (hp : p.map (starRingEnd ℂ) = p) :
    (realPolynomial p).map (algebraMap ℝ ℂ) = p := by
  ext n
  rw [Polynomial.coeff_map, coeff_realPolynomial]
  have hc := congrArg (fun q : ℂ[X] => q.coeff n) hp
  change (p.map (starRingEnd ℂ)).coeff n = p.coeff n at hc
  rw [Polynomial.coeff_map] at hc
  exact Complex.conj_eq_iff_re.mp hc

noncomputable def approximant (s : Finset ι) (r : ι → ℂ) : ℝ[X] :=
  realPolynomial (cprod s r)

theorem approximant_map (s : Finset ι) (r : ι → ℂ) (e : ι ≃ ι)
    (hs : ∀ i, i ∈ s ↔ e i ∈ s)
    (hr : ∀ i, r (e i) = (starRingEnd ℂ) (r i)) :
    (approximant s r).map (algebraMap ℝ ℂ) = cprod s r :=
  realPolynomial_map (cprod_conj s r e hs hr)

theorem approximant_ne_zero (s : Finset ι) (r : ι → ℂ) (e : ι ≃ ι)
    (hs : ∀ i, i ∈ s ↔ e i ∈ s)
    (hr : ∀ i, r (e i) = (starRingEnd ℂ) (r i)) :
    approximant s r ≠ 0 := by
  intro h
  have he := approximant_map s r e hs hr
  rw [h, Polynomial.map_zero] at he
  exact cprod_ne_zero s r he.symm

theorem cprod_eval_zero_iff (s : Finset ι) (r : ι → ℂ)
    (hr : ∀ i ∈ s, r i ≠ 0) (z : ℂ) :
    (cprod s r).eval z = 0 ↔ ∃ i ∈ s, z = r i := by
  rw [cprod_eval, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, hz⟩
    refine ⟨i, hi, ?_⟩
    have he : (r i)⁻¹ * z = 1 := by linear_combination -hz
    calc
      z = r i * ((r i)⁻¹ * z) := by rw [← mul_assoc, mul_inv_cancel₀ (hr i hi), one_mul]
      _ = r i := by rw [he, mul_one]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by rw [inv_mul_cancel₀ (hr i hi), sub_self]⟩

theorem approximant_strip (s : Finset ι) (r : ι → ℂ) (e : ι ≃ ι)
    (hs : ∀ i, i ∈ s ↔ e i ∈ s)
    (hc : ∀ i, r (e i) = (starRingEnd ℂ) (r i))
    (hr : ∀ i ∈ s, r i ≠ 0) {B : ℝ}
    (hB : ∀ i ∈ s, (r i).im ^ 2 ≤ B)
    {z : ℂ} (hz : z ∈ ((approximant s r).map (algebraMap ℝ ℂ)).roots) :
    z.im ^ 2 ≤ B := by
  rw [approximant_map s r e hs hc] at hz
  have h := (Polynomial.mem_roots (cprod_ne_zero s r)).mp hz
  obtain ⟨i, hi, rfl⟩ := (cprod_eval_zero_iff s r hr z).mp h
  exact hB i hi

end ATK.N6CenteredProduct
#print axioms ATK.N6CenteredProduct.cprod_conj
#print axioms ATK.N6CenteredProduct.cprod_even
#print axioms ATK.N6CenteredProduct.coeff_realPolynomial
#print axioms ATK.N6CenteredProduct.realPolynomial_map
#print axioms ATK.N6CenteredProduct.approximant_map
#print axioms ATK.N6CenteredProduct.approximant_ne_zero
#print axioms ATK.N6CenteredProduct.cprod_eval_zero_iff
#print axioms ATK.N6CenteredProduct.approximant_strip

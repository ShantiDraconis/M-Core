import ATK.N6CenteredLimit
import Mathlib.Topology.Algebra.Polynomial

open Polynomial Complex Filter Topology
open scoped BigOperators
namespace ATK.N6CenteredProduct

variable {ι : Type*}

theorem genusOne_ne_zero {ρ c : ℂ} (hρ : ρ ≠ 0) (hc : ρ ≠ c) :
    genusOne (c/ρ) ≠ 0 := by
  unfold genusOne
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  intro h
  have he : c / ρ = 1 := by linear_combination -h
  exact hc ((div_eq_one_iff_eq hρ).mp he).symm

/-- A single normalized, even Hadamard approximation theorem. The hypotheses
refer to a canonical product with individual copies of its zeros, not RH. -/
theorem centered_assembly
    (ρ : ι → ℂ) (c d A B : ℂ) (hd : d ≠ 0)
    (S : ℕ → Finset ι) (hS : Tendsto S atTop atTop)
    (e f : ι ≃ ι)
    (he : ∀ n i, i ∈ S n ↔ e i ∈ S n)
    (hf : ∀ n i, i ∈ S n ↔ f i ∈ S n)
    (href : ∀ i, ρ (e i) = 2*c - ρ i)
    (hconj : ∀ i, (ρ (f i)-c)/d = (starRingEnd ℂ) ((ρ i-c)/d))
    (hρ : ∀ i, ρ i ≠ 0) (hc : ∀ i, ρ i ≠ c)
    (hsum : Summable (fun i => ‖ρ i‖⁻¹ ^ 2))
    (P : ℕ → C(ℂ, ℂ)) (F : C(ℂ, ℂ))
    (hP : Tendsto P atTop (𝓝 F))
    (hrep : ∀ n z, P n z = cexp (A + B*(c+d*z)) *
      ∏ i ∈ S n, genusOne ((c+d*z)/ρ i))
    (hF₀ : F 0 ≠ 0) (hFeven : ∀ z, F (-z) = F z)
    (R : ℝ) (hstrip : ∀ i, (((ρ i-c)/d).im)^2 ≤ R) :
    ∃ p : ℕ → ℝ[X], (∀ n, p n ≠ 0) ∧
      (∀ n z, z ∈ ((p n).map (algebraMap ℝ ℂ)).roots → z.im^2 ≤ R) ∧
      (∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n z => ((p n).map (algebraMap ℝ ℂ)).eval z)
          (fun z => (F 0)⁻¹ * F z) atTop K) := by
  let r : ι → ℂ := fun i => (ρ i-c)/d
  have hr : ∀ i, r i ≠ 0 := fun i => div_ne_zero (sub_ne_zero.mpr (hc i)) hd
  have hre : ∀ i, r (e i) = -r i := by
    intro i
    dsimp [r]
    rw [href]
    ring
  let Q : ℕ → C(ℂ, ℂ) := fun n =>
    ⟨fun z => (cprod (S n) r).eval z, (cprod (S n) r).continuous⟩
  let a : ℕ → ℂ := fun n => (P n 0)⁻¹
  let b : ℕ → ℂ := fun n => -(d*(B + ∑ i ∈ S n, (ρ i)⁻¹))
  let b₀ : ℂ := -(d*(B+c*∑' i, (ρ i * ρ (e i))⁻¹))
  have hP0 (n : ℕ) : P n 0 ≠ 0 := by
    rw [hrep]
    simp only [mul_zero, add_zero]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => genusOne_ne_zero (hρ i) (hc i))
  have ha : Tendsto a atTop (𝓝 (F 0)⁻¹) := by
    have h := ((ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hP)
      {0} isCompact_singleton).tendsto_at (Set.mem_singleton (0 : ℂ))
    exact h.inv₀ hF₀
  have hb : Tendsto b atTop (𝓝 b₀) := by
    have h := reflected_reciprocal_tendsto ρ c e S hS he href hρ hsum
    exact ((h.const_add B).const_mul d).neg
  have hQrep (n : ℕ) (z : ℂ) : Q n z = P n z * (a n * cexp (b n*z)) := by
    have H := normalized_product (S n) ρ c d (fun i _ => hρ i) (fun i _ => hc i) hd z
    have hbase : P n 0 = cexp (A+B*c) * ∏ i ∈ S n, genusOne (c/ρ i) := by
      rw [hrep]
      simp
    have hsplit : A+B*(c+d*z) = (A+B*c)+(B*d*z) := by ring
    change (cprod (S n) r).eval z = P n z * ((P n 0)⁻¹ * cexp (b n*z))
    rw [hrep, H, hsplit, Complex.exp_add]
    have hpow : B*d*z + d*z*(∑ i ∈ S n, (ρ i)⁻¹) + b n*z = 0 := by
      dsimp [b]
      ring
    have hepow : cexp (B*d*z) * cexp (d*z*(∑ i ∈ S n, (ρ i)⁻¹)) *
        cexp (b n*z) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add, hpow, Complex.exp_zero]
    symm
    calc
      _ = (P n 0 * (P n 0)⁻¹) * (cprod (S n) r).eval z *
          (cexp (B*d*z) * cexp (d*z*(∑ i ∈ S n, (ρ i)⁻¹)) * cexp (b n*z)) := by
        rw [hbase]
        ring
      _ = _ := by rw [hepow, mul_inv_cancel₀ (hP0 n), one_mul, mul_one]
  have hQeven (n : ℕ) (z : ℂ) : Q n (-z) = Q n z :=
    cprod_even (S n) r e (he n) hre z
  obtain ⟨_, hconv⟩ := compact_even_limit P Q F a b (F 0)⁻¹ b₀ ha hb
    (inv_ne_zero hF₀) hF₀ hP hQrep hQeven hFeven
  refine ⟨fun n => approximant (S n) r, ?_, ?_, ?_⟩
  · intro n
    exact approximant_ne_zero (S n) r f (hf n) hconj
  · intro n z hz
    exact approximant_strip (S n) r f (hf n) hconj (fun i _ => hr i)
      (fun i _ => hstrip i) hz
  · intro K hK
    apply (hconv K hK).congr
    filter_upwards [] with n
    intro z hz
    change (cprod (S n) r).eval z = ((approximant (S n) r).map (algebraMap ℝ ℂ)).eval z
    rw [approximant_map (S n) r f (hf n) hconj]

end ATK.N6CenteredProduct
#print axioms ATK.N6CenteredProduct.genusOne_ne_zero
#print axioms ATK.N6CenteredProduct.centered_assembly

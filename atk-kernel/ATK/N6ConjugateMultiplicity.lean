import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open Filter Topology Complex
namespace ATK.N6ConjugateMultiplicity

/-- Order uniqueness needs only continuous, nonvanishing factors. This avoids
having to establish complex analyticity of the conjugated local factor. -/
theorem continuous_factor_order_unique {x : ℂ} {m n : ℕ} {a b : ℂ → ℂ}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (ha0 : a x ≠ 0) (hb0 : b x ≠ 0)
    (heq : ∀ᶠ z in 𝓝 x, (z-x)^m * a z = (z-x)^n * b z) : m = n := by
  have forbid (m n : ℕ) (a b : ℂ → ℂ) (ha : ContinuousAt a x)
      (hb : ContinuousAt b x) (ha0 : a x ≠ 0)
      (heq : ∀ᶠ z in 𝓝 x, (z-x)^m * a z = (z-x)^n * b z)
      (hlt : m < n) : False := by
    have hpun : ∀ᶠ z : ℂ in 𝓝[≠] x, z ≠ x := self_mem_nhdsWithin
    have hev : a =ᶠ[𝓝[≠] x] fun z => (z-x)^(n-m) * b z := by
      filter_upwards [heq.filter_mono nhdsWithin_le_nhds, hpun] with z hz hzx
      have hpow : (z-x) ≠ 0 := sub_ne_zero.mpr hzx
      have he : (z-x)^n = (z-x)^m * (z-x)^(n-m) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      rw [he, mul_assoc] at hz
      exact mul_left_cancel₀ (pow_ne_zero _ hpow) hz
    have hbc : ContinuousAt (fun z : ℂ => (z-x)^(n-m) * b z) x := by fun_prop
    have hlim : a x = (x-x)^(n-m) * b x :=
      tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] x)
        ha.continuousWithinAt hbc.continuousWithinAt hev
    exact ha0 (by simpa [Nat.sub_ne_zero_of_lt hlt] using hlim)
  rcases lt_trichotomy m n with h | h | h
  · exact (forbid m n a b ha hb ha0 heq h).elim
  · exact h
  · exact (forbid n m b a hb ha hb0 (heq.mono fun z hz => hz.symm) h).elim

/-- Pull a neighborhood statement back along complex conjugation. -/
theorem eventually_conj {x : ℂ} {p : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝 x, p z) : ∀ᶠ z in 𝓝 ((starRingEnd ℂ) x), p ((starRingEnd ℂ) z) := by
  have hc := Complex.continuous_conj.continuousAt (x := (starRingEnd ℂ) x)
  have ht : Tendsto (starRingEnd ℂ) (𝓝 ((starRingEnd ℂ) x)) (𝓝 x) := by
    simpa only [ContinuousAt, Complex.conj_conj] using hc
  exact ht.eventually h

/-- A Schwarz-symmetric function transports its nonzero continuous local
factor exactly to the conjugate point, including the exponent. -/
theorem conjugate_factor {f a : ℂ → ℂ} {x : ℂ} {m : ℕ}
    (hsym : ∀ z, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z))
    (ha : ContinuousAt a x) (ha0 : a x ≠ 0)
    (hfac : ∀ᶠ z in 𝓝 x, f z = (z-x)^m * a z) :
    ∃ b : ℂ → ℂ, ContinuousAt b ((starRingEnd ℂ) x) ∧ b ((starRingEnd ℂ) x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 ((starRingEnd ℂ) x), f z = (z-(starRingEnd ℂ) x)^m * b z := by
  let b : ℂ → ℂ := fun z => (starRingEnd ℂ) (a ((starRingEnd ℂ) z))
  have hc : ContinuousAt (starRingEnd ℂ) ((starRingEnd ℂ) x) :=
    Complex.continuous_conj.continuousAt
  have hax : ContinuousAt a ((starRingEnd ℂ) ((starRingEnd ℂ) x)) := by simpa using ha
  refine ⟨b, Complex.continuous_conj.continuousAt.comp (hax.comp hc), ?_, ?_⟩
  · dsimp [b]
    simpa using ha0
  · filter_upwards [eventually_conj hfac] with z hz
    have h := congrArg (starRingEnd ℂ) hz
    rw [hsym] at h
    simp only [map_mul, map_pow, map_sub, Complex.conj_conj] at h
    exact h

/-- Equality of finite exponents whenever both analytic points have a local
factorization. The statement is independent of the version-specific order API. -/
theorem conjugate_finite_exponents {f a b : ℂ → ℂ} {x : ℂ} {m n : ℕ}
    (hsym : ∀ z, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z))
    (ha : ContinuousAt a x) (ha0 : a x ≠ 0)
    (hb : ContinuousAt b ((starRingEnd ℂ) x)) (hb0 : b ((starRingEnd ℂ) x) ≠ 0)
    (hm : ∀ᶠ z in 𝓝 x, f z = (z-x)^m * a z)
    (hn : ∀ᶠ z in 𝓝 ((starRingEnd ℂ) x), f z = (z-(starRingEnd ℂ) x)^n * b z) : m = n := by
  obtain ⟨g, hg, hg0, hgm⟩ := conjugate_factor hsym ha ha0 hm
  apply continuous_factor_order_unique hg hb hg0 hb0
  filter_upwards [hgm, hn] with z hz hz'
  exact hz.symm.trans hz' 

/-- Conjugation also preserves local vanishing, so the infinite-order case
is not accidentally identified with a finite zero. -/
theorem conjugate_eventually_zero_iff (f : ℂ → ℂ)
    (hsym : ∀ z, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) (x : ℂ) :
    (∀ᶠ z in 𝓝 x, f z = 0) ↔ (∀ᶠ z in 𝓝 ((starRingEnd ℂ) x), f z = 0) := by
  have step (w : ℂ) (h : ∀ᶠ z in 𝓝 w, f z = 0) :
      ∀ᶠ z in 𝓝 ((starRingEnd ℂ) w), f z = 0 := by
    filter_upwards [eventually_conj h] with z hz
    rw [hsym] at hz
    exact (starRingEnd ℂ).injective (by simpa using hz)
  exact ⟨step x, fun h => by simpa only [Complex.conj_conj] using step _ h⟩

end ATK.N6ConjugateMultiplicity

#print axioms ATK.N6ConjugateMultiplicity.continuous_factor_order_unique
#print axioms ATK.N6ConjugateMultiplicity.eventually_conj
#print axioms ATK.N6ConjugateMultiplicity.conjugate_factor
#print axioms ATK.N6ConjugateMultiplicity.conjugate_finite_exponents
#print axioms ATK.N6ConjugateMultiplicity.conjugate_eventually_zero_iff

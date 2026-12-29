import ATK.N6ConjugateMultiplicity
import Mathlib.Analysis.Analytic.Order

open Filter Topology Complex
namespace ATK.N6ConjugateMultiplicity

/-- Complete vanishing-order invariance, including infinite order, in the
cached Mathlib order API. The finite-exponent proof above is API-independent. -/
theorem analytic_order_conj {f : ℂ → ℂ} {x : ℂ}
    (hsym : ∀ z, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z))
    (ha : AnalyticAt ℂ f x) (hb : AnalyticAt ℂ f ((starRingEnd ℂ) x)) :
    ha.order = hb.order := by
  by_cases htop : ha.order = ⊤
  · rw [htop]
    exact (hb.order_eq_top_iff.mpr ((conjugate_eventually_zero_iff f hsym x).mp
      (ha.order_eq_top_iff.mp htop))).symm
  · have htop' : hb.order ≠ ⊤ := fun h =>
      htop (ha.order_eq_top_iff.mpr ((conjugate_eventually_zero_iff f hsym x).mpr
        (hb.order_eq_top_iff.mp h)))
    obtain ⟨a, ha', ha0, hfa⟩ := ha.order_ne_top_iff.mp htop
    obtain ⟨b, hb', hb0, hfb⟩ := hb.order_ne_top_iff.mp htop'
    have hn : ha.order.toNat = hb.order.toNat :=
      conjugate_finite_exponents hsym ha'.continuousAt ha0 hb'.continuousAt hb0
        (by simpa only [smul_eq_mul] using hfa)
        (by simpa only [smul_eq_mul] using hfb)
    calc
      ha.order = (ha.order.toNat : ℕ∞) := (ENat.coe_toNat htop).symm
      _ = (hb.order.toNat : ℕ∞) := congrArg (fun n : ℕ => (n : ℕ∞)) hn
      _ = hb.order := ENat.coe_toNat htop'

end ATK.N6ConjugateMultiplicity
#print axioms ATK.N6ConjugateMultiplicity.analytic_order_conj

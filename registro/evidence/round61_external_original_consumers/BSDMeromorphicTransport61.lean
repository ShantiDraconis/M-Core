import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.SetTheory.Cardinal.ToNat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.NormNum
open Set Filter Topology

namespace BSDMeromorphicTransport61
-- External continuation F may have artificial values at isolated points.
-- The correct transport is equality of germs off the center, not pointwise equality.
theorem meromorphic_agreement_at_one
    (F G : ℂ → ℂ) (hF : Meromorphic F) (hG : Differentiable ℂ G)
    (hAgree : ∀ s : ℂ, 3/2 < s.re → F s = G s) :
    F =ᶠ[𝓝[≠] (1:ℂ)] G := by
  have hGm : Meromorphic G := fun s => (hG.analyticAt s).meromorphicAt
  have hD : Meromorphic (F - G) := fun s => (hF s).sub (hGm s)
  have hD2 : meromorphicOrderAt (F-G) (2:ℂ) = ⊤ := by
    apply (meromorphicOrderAt_eq_top_iff).2
    have hopen : IsOpen {s : ℂ | 3/2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2:ℂ) ∈ {s : ℂ | 3/2 < s.re} := by norm_num
    have hN : ∀ᶠ s in 𝓝 (2:ℂ), 3/2 < s.re := hopen.mem_nhds hmem
    filter_upwards [hN.filter_mono nhdsWithin_le_nhds] with s hs
    simp [Pi.sub_apply, hAgree s hs]
  have hD1 : meromorphicOrderAt (F-G) (1:ℂ) = ⊤ :=
    (show MeromorphicOn (F-G) univ from fun s _ => hD s).meromorphicOrderAt_eq_top_of_isPreconnected
      isPreconnected_univ (mem_univ (2:ℂ)) (mem_univ (1:ℂ)) hD2
  have hh := (meromorphicOrderAt_eq_top_iff).1 hD1
  filter_upwards [hh] with s hs
  exact sub_eq_zero.mp hs

theorem analytic_order_transport
    (F G : ℂ → ℂ) (n : ℕ)
    (hF : Meromorphic F) (hG : Differentiable ℂ G)
    (hAgree : ∀ s : ℂ, 3/2 < s.re → F s = G s)
    (hOrder : meromorphicOrderAt F 1 = (n: WithTop ℤ)) :
    analyticOrderAt G 1 = (n:ℕ∞) := by
  have he := meromorphicOrderAt_congr (meromorphic_agreement_at_one F G hF hG hAgree)
  have h := (hG.analyticAt 1).meromorphicOrderAt_eq
  rw [← he, hOrder] at h
  cases hn : analyticOrderAt G 1 with
  | top => simp [hn] at h
  | coe k =>
    simp only [hn, ENat.map_natCast] at h
    exact_mod_cast h.symm

theorem rank_conversion {A : Type*} [AddCommGroup A] [Module ℤ A]
    (hFin : Cardinal.toENat (Module.rank ℤ A) ≠ ⊤) :
    Cardinal.toENat (Module.rank ℤ A) = (Module.finrank ℤ A : ℕ∞) := by
  rw [← ENat.natCast_toNat hFin]
  rfl

#print axioms meromorphic_agreement_at_one
#print axioms analytic_order_transport
#print axioms rank_conversion
end BSDMeromorphicTransport61

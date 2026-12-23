import ATK.ConcreteSolutionEvidence
import ATK.RiemannConcrete
import ATK.Coexistence
import ATK.BealUniforme
import ATK.UniversalResidualIdentity
import ATK.UnifiedResidualDynamics
import ATK.RouteExclusion

namespace Shanti.ConcreteDissipationChain
open ATK.Conditional.Riemann ATK.RiemannConcrete
open ATK.UnifiedObligations

-- Independent upper estimate from any actual approximation coefficients.
theorem rh_candidate_bound (N : ℕ) (c : Fin N → ℝ) (e : ℝ)
    (h : residualSq N c ≤ e) : DN N ≤ e :=
  (DN_le_residualSq N c).trans h

-- Independent lower estimate on the gain over any block.
theorem rh_block_gain (n m : ℕ) (c : Fin m → ℝ) (l u : ℝ)
    (hl : l ≤ DN n) (hu : residualSq m c ≤ u) :
    l - u ≤ DN n - DN m := by
  have h := rh_candidate_bound m c u hu
  linarith

-- Accumulated loss: existing concrete theorem, not a presumed divergence.
theorem rh_zero_of_loss
    (h : ∀ B : ℝ, ∃ N : ℕ,
      B < ∑ n ∈ Finset.range N, (1 - DN (n+1) / DN n)) :
    (⨅ n, DN n) = 0 :=
  DN_iInf_zero_of_unbounded_relative_loss h

def rh_witness (h : PSum ((⨅ n, DN n) = 0) (0 < ⨅ n, DN n)) :
    PSum RiemannHypothesis (¬ RiemannHypothesis) :=
  match h with
  | .inl z => .inl (rh_unificada.mpr z)
  | .inr p => .inr (nao_rh_unificada.mpr p)

-- Beal: only the complement of the established infinite family is required.
theorem beal_residual_domain
    (remaining : ∀ a b c x y z : ℕ,
      0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
      ¬ (3 ∣ Nat.gcd (Nat.gcd x y) z ∨ 4 ∣ Nat.gcd (Nat.gcd x y) z) →
      a ^ x + b ^ y = c ^ z →
      ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c)
    (a b c x y z : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (he : a ^ x + b ^ y = c ^ z) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  by_cases h : 3 ∣ Nat.gcd (Nat.gcd x y) z ∨ 4 ∣ Nat.gcd (Nat.gcd x y) z
  · exact ATK.BealUniforme.beal_familia ha hb hc h he
  · exact remaining a b c x y z ha hb hc hx hy hz h he

noncomputable def partialRoot :
    ATK.Coexistence.FINAL_ROOT_MATH ATK.Coexistence.specSeteParcial :=
  ATK.Coexistence.finalRootMathParcial

#print axioms rh_candidate_bound
#print axioms rh_block_gain
#print axioms rh_zero_of_loss
#print axioms rh_witness
#print axioms beal_residual_domain
#print axioms partialRoot
end Shanti.ConcreteDissipationChain

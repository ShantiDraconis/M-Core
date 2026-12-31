import ATK.BealOddPrimePowerResidual56
import ATK.BealCompleto
namespace ATK.BealOddPrimePowerResidual56
open ATK.Conditional.Beal ATK.BealReduction

/-- Actual Beal conclusion on the newly covered infinite base-sensitive family. -/
theorem covered_common_prime {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hx : 2<x) (hy : 2<y)
    (hz : 2<z) (hcov : CoveredOddPrimePower a b x y z)
    (he : a^x+b^y=c^z) : ∃ p, Nat.Prime p ∧ p∣a ∧ p∣b ∧ p∣c := by
  have hn : ¬ Nat.Coprime a b := fun h => covered_no_primitive ha hb hc h hcov he
  obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact ⟨p,hp,hpa,hpb,primo_ab_divide_c hp (by omega) (by omega) he hpa hpb⟩

theorem covered_gcd_lower {a b c x y z : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hx : 2<x) (hy : 2<y) (hz : 2<z) (hcov : CoveredOddPrimePower a b x y z)
    (he : a^x+b^y=c^z) : 1 < Nat.gcd a (Nat.gcd b c) :=
  (one_lt_gcd_iff ha).2 (covered_common_prime ha hb hc hx hy hz hcov he)

theorem producer_pairwise (h : ExclusaoResidualOddPrimePower) :
    ATK.BealFermatDescent.ExclusaoResidualDescidaPairwise :=
  ATK.BealFermatDescent.descida_iff_pairwise.mp (original_consumer h)

theorem producer_final (h : ExclusaoResidualOddPrimePower) :
    ATK.BealCompleto.ExclusaoResidualFinal :=
  ATK.BealCompleto.residual_de_beal (beal_iff_residual_odd_prime_power.mpr h)

theorem producer_small_exponents (h : ExclusaoResidualOddPrimePower) :
    GCDLowerBoundSmallExponents := by
  intro a b c x y z ha hb hc hx hy hz _ he
  exact (beal_iff_gcdLowerBound.mp (beal_iff_residual_odd_prime_power.mpr h))
    a b c x y z ha hb hc hx hy hz he

#print axioms covered_common_prime
#print axioms covered_gcd_lower
#print axioms producer_pairwise
#print axioms producer_final
#print axioms producer_small_exponents
end ATK.BealOddPrimePowerResidual56

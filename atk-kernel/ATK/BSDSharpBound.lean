import ATK.BSDSharpRecurrence
import ATK.BSDGlobalEuler
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

namespace ATK.BSDEulerPointCount
open WeierstrassCurve ATK.BSDEulerLocalCoefficients ATK.BSDLocalFactors
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (E : WeierstrassCurve K)

theorem local_bound_sharp (hq : 2 ≤ residueCard R) (k : ℕ) :
    (E.localEulerFactor R (residueCard R ^ k)).natAbs ≤ residueCard R ^ k := by
  rw [local_primePower R E (by omega : 1 < residueCard R)]
  by_cases hg : (E.minimal R).HasGoodReduction R
  · rw [good_series R E hg]
    let _ : Finite (IsLocalRing.ResidueField R) :=
      Nat.finite_of_card_ne_zero (by change residueCard R ≠ 0; omega)
    have h := point_count ((E.minimal R).reduction R).toAffine
    exact goodCoeff_sharp hq (trace_bound_from_point_count _ _ h.1 h.2) k
  · by_cases hs : (E.minimal R).HasSplitMultiplicativeReduction R
    · rw [split_series R E hg hs]
      exact (badCoeff_bound (by decide : (1:ℤ).natAbs ≤ 1) k).trans (Nat.one_le_pow _ _ (by omega))
    · by_cases hm : (E.minimal R).HasMultiplicativeReduction R
      · rw [nonsplit_series R E hg hs hm]
        exact (badCoeff_bound (by decide : (-1:ℤ).natAbs ≤ 1) k).trans (Nat.one_le_pow _ _ (by omega))
      · rw [additive_series R E hg hs hm]
        exact (badCoeff_bound (by decide : (0:ℤ).natAbs ≤ 1) k).trans (Nat.one_le_pow _ _ (by omega))
end ATK.BSDEulerPointCount

namespace ATK.BSDGlobalEuler
open ArithmeticFunction IsDedekindDomain NumberField
open ATK.BSDEulerLocalCoefficients

theorem lFunction_primePower_bound_sharp (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : (E.LFunction (p ^ k)).natAbs ≤ p ^ k := by
  let v : RatPlace := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  have hv : primeOf v = p :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
  have hc : residueCard (v.adicCompletionIntegers ℚ) = p := (residueCard_eq_prime v).trans hv
  have h := ATK.BSDEulerPointCount.local_bound_sharp (v.adicCompletionIntegers ℚ)
    (E.baseChange (v.adicCompletion ℚ)) (by rw [hc]; exact hp.two_le) k
  rw [hc] at h
  rw [← hv, lFunction_primePower, hv]
  exact h

theorem lFunction_abs_bound_sharp (E : WeierstrassCurve ℚ) (n : ℕ) :
    |E.LFunction n| ≤ (n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst n; simp
  · have hn0 : n ≠ 0 := h.ne'
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
      (lFunction_multiplicative E) hn0]
    unfold Finsupp.prod
    rw [Finset.abs_prod]
    calc _ ≤ ∏ p ∈ n.factorization.support, (p:ℤ)^n.factorization p := by
          refine Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) (fun p hp => ?_)
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
          rw [Int.abs_eq_natAbs, ← Int.natCast_pow]
          exact_mod_cast lFunction_primePower_bound_sharp E hpr (n.factorization p)
      _ = (n:ℤ) := by
        have h := Nat.prod_factorization_pow_eq_self hn0
        unfold Finsupp.prod at h
        exact_mod_cast h
end ATK.BSDGlobalEuler

#print axioms ATK.BSDEulerPointCount.local_bound_sharp
#print axioms ATK.BSDGlobalEuler.lFunction_primePower_bound_sharp
#print axioms ATK.BSDGlobalEuler.lFunction_abs_bound_sharp

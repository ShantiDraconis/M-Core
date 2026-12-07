import ATK.ContracaoDN

namespace ATK.ProducerAnalytic
open ATK.Conditional.Riemann ATK.RiemannConcrete ATK.BaezDuarteBridge
open Filter Topology

-- A sequence of certified residual witnesses is enough; no rate is required.
theorem rh_of_arbitrarily_small_residual
    (h : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∃ c : Fin N → ℝ, residualSq N c < e) :
    RiemannHypothesis := by
  have hz : (⨅ N, DN N) = 0 := by
    by_contra hn
    have hp : 0 < (⨅ N, DN N) :=
      lt_of_le_of_ne ATK.ContracaoDN.Dinf_nonneg (Ne.symm hn)
    obtain ⟨N, c, hc⟩ := h _ hp
    have h1 := ciInf_le ATK.ContracaoDN.bdd_DN N
    have h2 : DN N ≤ residualSq N c := by
      apply ciInf_le
      exact ⟨0, by rintro _ ⟨a, rfl⟩
                   exact MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)⟩
    exact (not_lt_of_ge (h1.trans h2)) hc
  exact riemann_of_iInf_zero hz

-- Algebraic obstruction behind the scalar cubic energy estimate.
-- With y = 1/sqrt(1-t), y' = y^3/2; the following identity
-- is the squared form of that computation, for t < 1.
theorem cubic_profile_identity (t : ℝ) (ht : t < 1) :
    (1 / Real.sqrt (1-t))^2 * (1-t) = 1 := by
  have hp : 0 < 1-t := sub_pos.mpr ht
  have hs : Real.sqrt (1-t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  rw [div_pow, one_pow, Real.sq_sqrt hp.le]
  field_simp [ne_of_gt hp]

end ATK.ProducerAnalytic
#print axioms ATK.ProducerAnalytic.rh_of_arbitrarily_small_residual
#print axioms ATK.ProducerAnalytic.cubic_profile_identity

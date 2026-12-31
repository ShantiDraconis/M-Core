import ATK.BDCellArithmetic20261231

/-! Exact triangular interpolation of the actual arithmetic cell intercepts.
An independent coefficient beyond the observed cells eliminates the exterior
slope without changing any observed intercept. The near-origin tail survives. -/
open MeasureTheory Set
open ATK.Conditional.Riemann ATK.BaezDuarteBridge ATK.BDCellArithmetic

namespace ATK.BDPrefixExactCorrection

noncomputable def extend {N : ℕ} (c : Fin N → ℝ) (v : ℝ) : Fin (N+1) → ℝ :=
  Fin.lastCases v c

theorem extend_intercept {N : ℕ} (c : Fin N → ℝ) (v : ℝ) (k : ℕ) :
    intercept (extend c v) k = intercept c k + v * ((k / (N+1) : ℕ) : ℝ) := by
  unfold intercept
  rw [Fin.sum_univ_castSucc]
  simp [extend]
  ring

theorem extend_prefix {N : ℕ} (c : Fin N → ℝ) (v : ℝ) (k : ℕ) (hk : k ≤ N) :
    intercept (extend c v) k = intercept c k := by
  rw [extend_intercept, Nat.div_eq_of_lt (show k < N+1 by omega)]
  simp

/-- Every finite sequence of actual intercept values has an exact real
coefficient realization; uniqueness is the previously certified theorem. -/
theorem intercept_interpolation (N : ℕ) (f : ℕ → ℝ) :
    ∃ c : Fin N → ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ N → intercept c k = f k := by
  induction N with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    intro k h1 h2
    omega
  | succ N ih =>
    obtain ⟨c,hc⟩ := ih
    let v := f (N+1) - intercept c (N+1)
    refine ⟨extend c v, ?_⟩
    intro k hk1 hk2
    by_cases h : k ≤ N
    · exact (extend_prefix c v k h).trans (hc k hk1 h)
    · have he : k = N+1 := by omega
      subst k
      rw [extend_intercept, Nat.div_self (by omega : 0 < N+1)]
      simp [v]

theorem extend_tailS {N : ℕ} (c : Fin N → ℝ) (v : ℝ) :
    tailS (extend c v) = tailS c + v / ((N:ℝ)+1) := by
  unfold tailS
  rw [Fin.sum_univ_castSucc]
  simp [extend]

/-- Cancel the exact exterior slope while leaving all earlier intercepts
unchanged. This uses one additional coefficient with index N+1. -/
noncomputable def correctSlope {N : ℕ} (c : Fin N → ℝ) : Fin (N+1) → ℝ :=
  extend c (-((N:ℝ)+1)*tailS c)

theorem correctSlope_tailS {N : ℕ} (c : Fin N → ℝ) :
    tailS (correctSlope c) = 0 := by
  rw [correctSlope, extend_tailS]
  have h : ((N:ℝ)+1) ≠ 0 := by positivity
  field_simp
  ring

theorem correctSlope_prefix {N : ℕ} (c : Fin N → ℝ) (k : ℕ) (hk : k ≤ N) :
    intercept (correctSlope c) k = intercept c k :=
  extend_prefix c _ k hk

/-- Exact simultaneous realization: residual is identically prescribed on
each of the first N reciprocal cells. No assertion of a vanishing full tail. -/
theorem residual_interpolation (N : ℕ) (f : ℕ → ℝ) :
    ∃ c : Fin (N+1) → ℝ, tailS c = 0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ t ∈ ATK.OmegaGramL2.step k, res c t = f k := by
  obtain ⟨c,hc⟩ := intercept_interpolation N f
  refine ⟨correctSlope c, correctSlope_tailS c, ?_⟩
  intro k hk1 hk2 t ht
  rw [residual_cell _ (by omega) ht, correctSlope_tailS, correctSlope_prefix _ _ hk2,
    hc k hk1 hk2, zero_div, sub_zero]

/-- Arbitrarily many leading residual cells and the full exterior tail can
be annulled simultaneously in the *native* residual; the near-origin
tail remains, and must be controlled independently. -/
theorem residual_prefix_exact_zero (N : ℕ) :
    ∃ c : Fin (N+1) → ℝ, tailS c = 0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ t ∈ ATK.OmegaGramL2.step k, res c t = 0 :=
  residual_interpolation N (fun _ => 0)

/-- Exact energy for prescribed finite intercepts with zero exterior slope:
the remaining near-origin integral is retained, not declared zero. -/
theorem residual_energy_interpolation (N : ℕ) (f : ℕ → ℝ) :
    ∃ c : Fin (N+1) → ℝ, tailS c = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ N → intercept c k = f k) ∧
      residualSq (N+1) c =
        (∑ j ∈ Finset.range N, f (j+1)^2 / (((j:ℝ)+1)*((j:ℝ)+2))) +
        ∫ t in Ioc (0:ℝ) (1/((N:ℝ)+1)), res c t ^ 2 := by
  obtain ⟨c,hc⟩ := intercept_interpolation N f
  let d := correctSlope c
  have ht : tailS d = 0 := correctSlope_tailS c
  have hi : ∀ k : ℕ, 1 ≤ k → k ≤ N → intercept d k = f k := by
    intro k hk1 hk2
    exact (correctSlope_prefix c k hk2).trans (hc k hk1 hk2)
  refine ⟨d,ht,hi,?_⟩
  rw [residual_cut_exact d N, ht]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, sub_zero, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hi (j+1) (by omega) (by have := Finset.mem_range.mp hj; omega)]
  ring

theorem residual_energy_concentrated_near_origin (N : ℕ) :
    ∃ c : Fin (N+1) → ℝ, tailS c = 0 ∧
      residualSq (N+1) c = ∫ t in Ioc (0:ℝ) (1/((N:ℝ)+1)), res c t^2 := by
  obtain ⟨c,ht,_,he⟩ := residual_energy_interpolation N (fun _ => 0)
  exact ⟨c,ht,by simpa using he⟩

#print axioms residual_energy_interpolation
#print axioms residual_energy_concentrated_near_origin
#print axioms extend_intercept
#print axioms extend_prefix
#print axioms intercept_interpolation
#print axioms extend_tailS
#print axioms correctSlope_tailS
#print axioms correctSlope_prefix
#print axioms residual_interpolation
#print axioms residual_prefix_exact_zero
end ATK.BDPrefixExactCorrection

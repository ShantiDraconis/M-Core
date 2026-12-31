import ATK.BDSquarefreeDensityFloor20261231

namespace ATK.BDMobiusArithmetic

/-- Exact normalized lower bound retaining both finite boundary terms. -/
theorem native_scaled_explicit_floor (N : ℕ) (hN : 1≤N) (v w : ℝ) :
    1/64-(Nat.sqrt (2*(N+1)):ℝ)/(16*((N:ℝ)+1))-
      1/(16*((N:ℝ)+1)) ≤ ((N:ℝ)+1)*
      ATK.Conditional.Riemann.residualSq (4*(N+1)) (threeCoeff N v w) := by
  have h := mul_le_mul_of_nonneg_left (native_squarefree_explicit_floor N hN v w)
    (show 0≤(N:ℝ)+1 by positivity)
  convert h using 1
  have hN' : (N:ℝ)+1≠0 := by positivity
  field_simp <;> ring

/-- Every constant strictly below 1/64 is an eventual lower bound for
the normalized residual, uniformly in every real coefficient pair.
The proof keeps the square-root and endpoint contributions until
the last step. The constant 1/64 is a certified lower liminf bound,
not an equality for the residual or for the unrestricted infimum. -/
theorem native_scaled_eventual_floor (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → ∀ v w : ℝ,
      1/64-ε ≤ ((N:ℝ)+1)*
        ATK.Conditional.Riemann.residualSq (4*(N+1)) (threeCoeff N v w) := by
  obtain ⟨K,hK⟩ := exists_nat_ge (max (2/ε^2) (1/ε))
  refine ⟨K+1,fun N hN v w => ?_⟩
  let a : ℝ := (N:ℝ)+1
  have ha : 0<a := by dsimp [a]; positivity
  have hNa : (K:ℝ)≤a := by
    dsimp [a]
    have hKN : (K:ℝ)≤N := by exact_mod_cast (show K≤N by omega)
    linarith
  have h2 : 2/ε^2≤a := (le_max_left _ _).trans (hK.trans hNa)
  have h1 : 1/ε≤a := (le_max_right _ _).trans (hK.trans hNa)
  have hmul1 : 1≤a*ε := (div_le_iff₀ hε).1 h1
  have hmul2 : 2≤a*ε^2 := (div_le_iff₀ (sq_pos_of_pos hε)).1 h2
  have hs : (Nat.sqrt (2*(N+1)):ℝ)^2≤2*a := by
    dsimp [a]
    exact_mod_cast (show (Nat.sqrt (2*(N+1)))^2≤2*(N+1) from Nat.le_sqrt'.mp le_rfl)
  have hr : (Nat.sqrt (2*(N+1)):ℝ)≤a*ε := by
    by_contra! hc
    have hlt := (sq_lt_sq₀ (mul_nonneg ha.le hε.le) (by positivity)).2 hc
    have hm := mul_le_mul_of_nonneg_left hmul2 ha.le
    nlinarith
  have he1 : (Nat.sqrt (2*(N+1)):ℝ)/(16*a)≤ε/16 := by
    apply (div_le_iff₀ (by positivity : 0<16*a)).2
    nlinarith
  have he2 : (1:ℝ)/(16*a)≤ε/16 := by
    apply (div_le_iff₀ (by positivity : 0<16*a)).2
    nlinarith
  have h := native_scaled_explicit_floor N (by omega) v w
  change 1/64-(Nat.sqrt (2*(N+1)):ℝ)/(16*a)-1/(16*a)≤_ at h
  linarith

#print axioms native_scaled_explicit_floor
#print axioms native_scaled_eventual_floor
end ATK.BDMobiusArithmetic

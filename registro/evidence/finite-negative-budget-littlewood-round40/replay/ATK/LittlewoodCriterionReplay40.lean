import ClayRiemannProof.Biblioteca.Refutacao

namespace Round40Littlewood
open ATK.ZeroClasses.Mertens

theorem mertens_cast_eq_M (x : ℝ) :
    (ClayRiemannProof.Biblioteca.mertens x : ℝ) = M ⌊x⌋₊ := by
  rw [ClayRiemannProof.Biblioteca.mertens, M, Int.cast_sum]
  apply Finset.sum_subset
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact Finset.mem_range.mpr (by omega)
  · intro n hn hn'
    have hn0 : n = 0 := by
      rw [Finset.mem_range] at hn
      by_contra h
      apply hn'
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    subst n
    simp

theorem mertens_real_iff : MertensFraco ↔ (∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |(ClayRiemannProof.Biblioteca.mertens x : ℝ)| ≤ C * x ^ (1 / 2 + ε)) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    have hC0 : 0 ≤ C := by
      have hh := hC 0
      simp at hh
      exact (abs_nonneg _).trans hh
    refine ⟨C * (2 : ℝ) ^ (1 / 2 + ε), fun x hx => ?_⟩
    rw [mertens_cast_eq_M]
    have hf : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hb : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ 2 * x := by linarith
    have t := Real.rpow_le_rpow (by positivity : 0 ≤ ((⌊x⌋₊ : ℕ) : ℝ) + 1) hb (by linarith : 0 ≤ 1 / 2 + ε)
    calc
      |M ⌊x⌋₊| ≤ C * (((⌊x⌋₊ : ℕ) : ℝ) + 1) ^ (1 / 2 + ε) := hC _
      _ ≤ C * (2*x) ^ (1/2+ε) := mul_le_mul_of_nonneg_left t hC0
      _ = (C * (2:ℝ) ^ (1/2+ε))*x^(1/2+ε) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)) (by linarith : 0 ≤ x)]
        ring
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    let C' := max C 0
    refine ⟨C', fun N => ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [M, C']
    · have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
      have hh := hC (N:ℝ) hN1
      rw [mertens_cast_eq_M, Nat.floor_natCast] at hh
      calc
        |M N| ≤ C*(N:ℝ)^(1/2+ε) := hh
        _ ≤ C'*(N:ℝ)^(1/2+ε) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ C'*((N:ℝ)+1)^(1/2+ε) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (le_max_right _ _)

theorem row1748 : ClayRiemannProof.Biblioteca.CriterioDeLittlewood :=
  ATK.ZeroClasses.Mertens.rh_iff_mertens.trans mertens_real_iff

theorem replay_row1748
    (hs : ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∃ x : ℝ, 1 ≤ x ∧ C * x ^ (1 / 2 + ε) < |(ClayRiemannProof.Biblioteca.mertens x : ℝ)|) :
    ¬ RiemannHypothesis :=
  ClayRiemannProof.Biblioteca.refuta_por_mertens row1748 hs
#print axioms mertens_cast_eq_M
#print axioms mertens_real_iff
#print axioms row1748
#print axioms replay_row1748
end Round40Littlewood

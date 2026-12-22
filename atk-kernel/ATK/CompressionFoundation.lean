import ATK.ZeroInfinityDuality

namespace ATK.CompressionFoundation

theorem contraction (D : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (step : ∀ n, D (n+1) ≤ q * D n) :
    ∀ n, D n ≤ q^n * D 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      D (n+1) ≤ q * D n := step n
      _ ≤ q * (q^n * D 0) := mul_le_mul_of_nonneg_left ih hq
      _ = q^(n+1) * D 0 := by rw [pow_succ]; ring

theorem obstruction (D : ℕ → ℝ) (b : ℝ) (hb : 0 < b)
    (bound : ∀ n, b ≤ D n) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, D n < ε) := by
  intro h
  obtain ⟨N, hN⟩ := h b hb
  exact (not_lt_of_ge (bound N)) (hN N (le_refl N))

theorem relative_step (d e : ℝ) (hd : d ≠ 0) :
    e = d * (1 - (d-e)/d) := by
  field_simp
  <;> ring

end ATK.CompressionFoundation

#print axioms ATK.CompressionFoundation.contraction
#print axioms ATK.CompressionFoundation.obstruction
#print axioms ATK.CompressionFoundation.relative_step

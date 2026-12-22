import ATK.ResiduoMoebius

/-!
# A rota não suavizada: passos de kernel da refutação de `W_N → 0`

Para os coeficientes de Möbius truncados e corrigidos (`ATK.ResiduoMoebius.B`):

* `B_bloco`: em `N ≤ m < 2N`, `B_N(m) = M(m) − M(N) + N·A_N` (Mertens deslocada por `C_N`).
* `bloco_cota`: `Σ_{N≤m<2N} B_N(m)² ≤ 4N² · Σ_{N≤m<2N} B_N(m)²/(m(m+1))`, logo
  `Σ_{N≤m<2N} (M(m) − C_N)² ≤ 4N²·W_N` com `C_N = M(N) − N·A_N`.

O restante do argumento (comparação de escalas sobrepostas ⇒ `C_N = o(√N)` nas escalas diádicas ⇒
`∫_N^{2N} M² = o(N²)` ⇒ `F(s) = ∫ M(x) x^{−s−1} dx = 1/(sζ(s))` contínua até `Re s = 1/2` com
`δ·F(ρ₀ + δ) → 0`, contra o polo de `1/(sζ)` num zero `ρ₀` da linha) é analítico e está registrado em
`docs/convergencia-unificada/ROTA_NAO_SUAVIZADA.md` com as dependências exatas.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ATK.RotaNaoSuavizada

open ATK.ResiduoMoebius

/-- **Bloco `[N, 2N)`**: `B_N(m) = M(m) − M(N) + N·A_N`. -/
theorem B_bloco {N m : ℕ} (hN : 1 ≤ N) (h1 : N ≤ m) (h2 : m < 2 * N) :
    B N m = ((M m : ℤ) : ℝ) - ((M N : ℤ) : ℝ) + N * A N := by
  rw [B_eq_soma_alta hN h1]
  have hdiv : ∀ k ∈ Ioc N m, m / k = 1 := by
    intro k hk; rw [mem_Ioc] at hk
    have h1 : m / k < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have h2 : 1 ≤ m / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have hN1 : m / N = 1 := by
    have h1 : m / N < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have h2 : 1 ≤ m / N := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  rw [sum_congr rfl fun k hk => by rw [hdiv k hk, Nat.cast_one, mul_one], hN1]
  have hM : ((M m : ℤ) : ℝ) - ((M N : ℤ) : ℝ) = ∑ k ∈ Ioc N m, (μ k : ℝ) := by
    simp only [M]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le N) h1]
    push_cast; ring
  rw [hM]; simp

/-- **Cota do bloco**: `Σ_{N≤m<2N} b_m² ≤ 4N²·Σ_{N≤m<2N} b_m²/(m(m+1))`. -/
theorem bloco_cota (N : ℕ) (hN : 1 ≤ N) (b : ℕ → ℝ) :
    ∑ m ∈ Ico N (2 * N), b m ^ 2 ≤
      4 * (N : ℝ) ^ 2 * ∑ m ∈ Ico N (2 * N), b m ^ 2 / ((m : ℝ) * (m + 1)) := by
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [mem_Ico] at hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hle : (m : ℝ) * (m + 1) ≤ 4 * (N : ℝ) ^ 2 := by
    have : (m : ℝ) + 1 ≤ 2 * N := by exact_mod_cast (show m + 1 ≤ 2 * N by omega)
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have := sq_nonneg (b m)
  nlinarith

/-- **Mertens deslocada no bloco**: `Σ_{N≤m<2N} (M(m) − C_N)² ≤ 4N²·Σ_{N≤m<2N} B_N(m)²/(m(m+1))`,
`C_N = M(N) − N·A_N`. -/
theorem mertens_bloco (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Ico N (2 * N), (((M m : ℤ) : ℝ) - (((M N : ℤ) : ℝ) - N * A N)) ^ 2 ≤
      4 * (N : ℝ) ^ 2 * ∑ m ∈ Ico N (2 * N), B N m ^ 2 / ((m : ℝ) * (m + 1)) := by
  have h := bloco_cota N hN (B N)
  refine le_trans (le_of_eq (sum_congr rfl fun m hm => ?_)) h
  rw [mem_Ico] at hm
  rw [B_bloco hN hm.1 hm.2]; ring

end ATK.RotaNaoSuavizada

#print axioms ATK.RotaNaoSuavizada.B_bloco
#print axioms ATK.RotaNaoSuavizada.bloco_cota
#print axioms ATK.RotaNaoSuavizada.mertens_bloco

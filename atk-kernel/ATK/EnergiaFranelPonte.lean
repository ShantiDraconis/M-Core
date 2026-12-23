import ATK.EnergiaFranel
import ATK.ResiduoMoebius

/-!
# Ponte `ATK.EnergiaFranel` ↔ `ATK.ResiduoMoebius`

`ATK.EnergiaFranel` foi escrito só sobre a Mathlib, com as definições `A` e `B` copiadas literalmente de
`ATK.ResiduoMoebius`. Aqui as duas são identificadas (`A_eq`, `B_eq`, por definição) e os resultados exatos
passam a valer para o `B_N` do kernel:

* `energia_periodica_B`, `energia_periodica_mmc`: `Σ_{r<L} B_N(r)² = L·(B̄² + V_N)`, em particular para
  `L = mmc(1, …, N)`.
* `cauda_exata_B`: `|Σ_{X≤m<X+H} B_N(m)²/(m(m+1)) − 𝒬_N(1/X − 1/(X+H))| ≤ C_N/(X(X+1))` para todo `H`.

Nada aqui decide `W_N → 0`, `D_N → 0` ou RH.
-/

open Finset

namespace ATK.EnergiaFranelPonte

open ATK.EnergiaFranel (Bbar V cM Cdisc peso)

theorem A_eq (N : ℕ) : ATK.EnergiaFranel.A N = ATK.ResiduoMoebius.A N := rfl

theorem B_eq (N m : ℕ) : ATK.EnergiaFranel.B N m = ATK.ResiduoMoebius.B N m := rfl

/-- **Energia periódica exata do `B_N` do kernel.** -/
theorem energia_periodica_B {N L : ℕ} (hN : 1 ≤ N) (hL : ∀ k ∈ Ioc 0 N, k ∣ L) :
    ∑ r ∈ range L, ATK.ResiduoMoebius.B N r ^ 2 =
      (L : ℝ) * (Bbar (cM N) N ^ 2 + V (cM N) N) := by
  rw [← ATK.EnergiaFranel.energia_periodica (cM N) N L hL]
  exact sum_congr rfl fun r _ => by rw [← B_eq, ATK.EnergiaFranel.B_eq_Bf hN]

theorem energia_periodica_mmc {N : ℕ} (hN : 1 ≤ N) :
    ∑ r ∈ range (ATK.ResiduoMoebius.L N), ATK.ResiduoMoebius.B N r ^ 2 =
      (ATK.ResiduoMoebius.L N : ℝ) * (Bbar (cM N) N ^ 2 + V (cM N) N) :=
  energia_periodica_B hN (fun _ hk => Finset.dvd_lcm hk)

/-- **Cauda exata do `B_N` do kernel**, uniforme em `H`. -/
theorem cauda_exata_B {N X : ℕ} (hN : 1 ≤ N) (hX : 1 ≤ X) (H : ℕ) :
    |∑ i ∈ range H, ATK.ResiduoMoebius.B N (X + i) ^ 2 * peso X i -
      (Bbar (cM N) N ^ 2 + V (cM N) N) * (1 / (X : ℝ) - 1 / ((X + H : ℕ) : ℝ))| ≤
      Cdisc (cM N) N / ((X : ℝ) * (X + 1)) := by
  have h := ATK.EnergiaFranel.cauda_exata (cM N) N X H hX
  have e : ∀ i ∈ range H, ATK.EnergiaFranel.Bf (cM N) N (X + i) ^ 2 * peso X i =
      ATK.ResiduoMoebius.B N (X + i) ^ 2 * peso X i := fun i _ => by
    rw [← ATK.EnergiaFranel.B_eq_Bf hN, B_eq]
  rwa [sum_congr rfl e] at h

end ATK.EnergiaFranelPonte

#print axioms ATK.EnergiaFranelPonte.B_eq
#print axioms ATK.EnergiaFranelPonte.energia_periodica_B
#print axioms ATK.EnergiaFranelPonte.energia_periodica_mmc
#print axioms ATK.EnergiaFranelPonte.cauda_exata_B

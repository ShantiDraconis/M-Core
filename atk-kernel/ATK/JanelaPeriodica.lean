import ATK.VarianciaPeriodica

open Finset Real

/-!
# Janela discreta da cauda da linha #984

Para `G(k) = Σ_{d≤N} c_d F_d(k)` (ondas serrote centradas, período comum `L`), `|c_d| ≤ 1`:

* `abs_F_le`, `abs_G_le`: `|F_d| ≤ 1/2` e `|G| ≤ N/2`;
* `soma_periodo_desloc`, `soma_q_periodos`: somas sobre períodos completos não dependem do início;
* `janela_le`: `Σ_{j<H} G(A+j)² ≤ H·V_N + L·N²/4` (resto de período);
* `janela_le_linear`: `Σ_{j<H} G(A+j)² ≤ (2/3)·H·N + L·N²/4`.

É o análogo discreto da cota de janela do texto do R101 (`(5/12)HN + (1/2)N²T_N²`), com a
constante 2/3 de `V_le_linear`. A cauda diádica do texto usa o modelo contínuo e não está aqui.
-/

namespace ATK.JanelaPeriodica
open ATK.CovarianciaPeriodica ATK.VarianciaPeriodica

/-- Soma das ondas serrote com coeficientes `c`. -/
noncomputable def G (c : ℕ → ℝ) (N k : ℕ) : ℝ := ∑ d ∈ Icc 1 N, c d * F d k

theorem abs_F_le (d k : ℕ) (hd : 1 ≤ d) : |F d k| ≤ 1 / 2 := by
  unfold F
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hm : ((k % d : ℕ) : ℝ) ≤ (d:ℝ) - 1 := by
    have : k % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
    have h2 : ((k % d : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub hd, Nat.cast_one] at h2
  have hm0 : (0:ℝ) ≤ ((k % d : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0, abs_le]
  constructor <;> nlinarith

theorem abs_G_le (c : ℕ → ℝ) (N k : ℕ) (hc : ∀ d ∈ Icc 1 N, |c d| ≤ 1) :
    |G c N k| ≤ N / 2 := by
  unfold G
  calc |∑ d ∈ Icc 1 N, c d * F d k| ≤ ∑ d ∈ Icc 1 N, |c d * F d k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Icc 1 N, (1:ℝ) / 2 := by
        apply sum_le_sum; intro d hd
        rw [abs_mul]
        have h1 := hc d hd
        have h2 := abs_F_le d k (mem_Icc.mp hd).1
        calc |c d| * |F d k| ≤ 1 * (1 / 2) :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 / 2 := one_mul _
    _ = N / 2 := by simp [Nat.card_Icc]; ring

theorem G_add (c : ℕ → ℝ) (N L k : ℕ) (hdiv : ∀ d ∈ Icc 1 N, d ∣ L) :
    G c N (k + L) = G c N k := by
  unfold G; apply sum_congr rfl; intro d hd; rw [F_add_mul d k L (hdiv d hd)]

theorem G_add_mul (c : ℕ → ℝ) (N L k m : ℕ) (hdiv : ∀ d ∈ Icc 1 N, d ∣ L) :
    G c N (k + m * L) = G c N k := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← add_assoc, G_add c N L _ hdiv, ih]

/-- Soma sobre um período completo não depende do início. -/
theorem soma_periodo_desloc (f : ℕ → ℝ) (L : ℕ) (hf : ∀ k, f (k + L) = f k) (A : ℕ) :
    ∑ j ∈ range L, f (A + j) = ∑ j ∈ range L, f j := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp
    obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ' (fun j => f (A + j))]
    have : f (A + 1 + M) = f (A + 0) := by
      rw [show A + 1 + M = A + (M + 1) by ring, hf, add_zero]
    rw [this]
    have h2 : ∀ j ∈ range M, f (A + 1 + j) = f (A + (j + 1)) := fun j _ => by ring_nf
    rw [sum_congr rfl h2]

/-- Soma sobre `q` períodos a partir de `A`. -/
theorem soma_q_periodos (f : ℕ → ℝ) (L : ℕ) (hf : ∀ k, f (k + L) = f k) (A q : ℕ) :
    ∑ j ∈ range (q * L), f (A + j) = q * ∑ j ∈ range L, f j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have : ∑ j ∈ range L, f (A + (q * L + j)) = ∑ j ∈ range L, f j := by
      rw [← soma_periodo_desloc f L hf (A + q * L)]
      apply sum_congr rfl; intro j _; ring_nf
    rw [this]; push_cast; ring

/-- **Janela discreta**: para `H` pontos consecutivos a partir de `A`, com `|c_d| ≤ 1`,
`Σ_{j<H} G(A+j)² ≤ H · V_N + L · N²/4`. -/
theorem janela_le (c : ℕ → ℝ) (N L A H : ℕ) (hL : 0 < L) (hdiv : ∀ d ∈ Icc 1 N, d ∣ L)
    (hc : ∀ d ∈ Icc 1 N, |c d| ≤ 1) :
    ∑ j ∈ range H, (G c N (A + j))^2 ≤ H * V c N L + L * ((N:ℝ)^2 / 4) := by
  set f : ℕ → ℝ := fun k => (G c N k)^2 with hfdef
  have hf : ∀ k, f (k + L) = f k := fun k => by simp only [hfdef, G_add c N L k hdiv]
  have hV : V c N L = (1 / L) * ∑ k ∈ range L, f k := by
    simp only [V, hfdef, G]
  have hVnn : 0 ≤ V c N L := by
    rw [hV]; apply mul_nonneg (by positivity); exact sum_nonneg fun _ _ => sq_nonneg _
  have hLR : (0:ℝ) < L := by exact_mod_cast hL
  have hsplit : H = H / L * L + H % L := (Nat.div_add_mod' H L).symm
  have hbound : ∀ k, f k ≤ (N:ℝ)^2 / 4 := fun k => by
    have h := abs_G_le c N k hc
    have h0 : 0 ≤ (N:ℝ) / 2 := by positivity
    have : (G c N k)^2 ≤ ((N:ℝ)/2)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    simp only [hfdef]; nlinarith
  calc ∑ j ∈ range H, f (A + j)
      = ∑ j ∈ range (H / L * L), f (A + j) + ∑ j ∈ range (H % L), f (A + (H / L * L + j)) := by
        conv_lhs => rw [hsplit]
        rw [sum_range_add]
    _ ≤ (H / L : ℕ) * ∑ j ∈ range L, f j + (H % L : ℕ) * ((N:ℝ)^2 / 4) := by
        apply add_le_add
        · rw [soma_q_periodos f L hf A]
        · calc ∑ j ∈ range (H % L), f (A + (H / L * L + j))
              ≤ ∑ _j ∈ range (H % L), (N:ℝ)^2 / 4 := sum_le_sum fun j _ => hbound _
            _ = (H % L : ℕ) * ((N:ℝ)^2 / 4) := by simp
    _ = ((H / L * L : ℕ) : ℝ) * V c N L + (H % L : ℕ) * ((N:ℝ)^2 / 4) := by
        rw [hV]; push_cast; field_simp
    _ ≤ H * V c N L + L * ((N:ℝ)^2 / 4) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ hVnn
          exact_mod_cast Nat.div_mul_le_self H L
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Nat.mod_lt H hL).le

/-- Com a cota da variância: `Σ_{j<H} G(A+j)² ≤ (2/3) H N + L N²/4`. -/
theorem janela_le_linear (c : ℕ → ℝ) (N L A H : ℕ) (hL : 0 < L)
    (hdiv : ∀ d ∈ Icc 1 N, d ∣ L) (hc : ∀ d ∈ Icc 1 N, |c d| ≤ 1) :
    ∑ j ∈ range H, (G c N (A + j))^2 ≤ (2/3) * H * N + L * ((N:ℝ)^2 / 4) := by
  have h1 := janela_le c N L A H hL hdiv hc
  have h2 := V_le_linear c N L hL hdiv hc
  have hH : (0:ℝ) ≤ H := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 hH]

end ATK.JanelaPeriodica

import ATK.EnergiaFranel.Jordan

/-!
# Energia periódica exata do resíduo de Möbius corrigido — parte 3: cauda certificada

* `B`: o resíduo `B_N(m) = 1 − Σ μ(k)⌊m/k⌋ + N A_N ⌊m/N⌋` (definição idêntica à de
  `ATK.ResiduoMoebius.B`); `B_eq_Bf`: `B_N(m) = Bf(c^M)(m)`.
* `janela_periodica`: janelas de uma sequência periódica de média zero são limitadas por `p·M`.
* `discrepancia`: **`|Σ_{X≤m<X+H} (B(m)² − 𝒬)| ≤ C`**, com 𝒬 = B̄² + V e
  `C = |B̄| Σ k|c_k| + (1/3) Σ_{a,b} |c_a||c_b| mmc(a,b)`, para todo `X` e `H`.
* `cauda_exata`: **`|Σ_{X≤m<X+H} B(m)²/(m(m+1)) − 𝒬(1/X − 1/(X+H))| ≤ C/(X(X+1))`**, uniforme em `H`.
* `truncamento`: `Σ_{X≤m<X+H} B(m)²/(m(m+1)) ≤ K²/X`, `K = 1 + Σ|c_k|`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ATK.EnergiaFranel

/-! ## O resíduo e a forma fracionária -/

/-- O resíduo `B_N(m)` (mesma definição de `ATK.ResiduoMoebius.B`). -/
noncomputable def B (N m : ℕ) : ℝ :=
  1 - ∑ k ∈ Ioc 0 N, (μ k : ℝ) * ((m / k : ℕ) : ℝ) + N * A N * ((m / N : ℕ) : ℝ)

theorem div_cast (m k : ℕ) (hk : 0 < k) :
    ((m / k : ℕ) : ℝ) = (m : ℝ) / k - ((m % k : ℕ) : ℝ) / k := by
  have h := Nat.div_add_mod m k
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  have : (k : ℝ) * ((m / k : ℕ) : ℝ) + ((m % k : ℕ) : ℝ) = m := by exact_mod_cast h
  linarith

theorem B_eq_Bf {N : ℕ} (hN : 1 ≤ N) (m : ℕ) : B N m = Bf (cM N) N m := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hs : ∑ k ∈ Ioc 0 N, (μ k : ℝ) * ((m / k : ℕ) : ℝ) =
      (m : ℝ) * A N - ∑ k ∈ Ioc 0 N, (μ k : ℝ) * (((m % k : ℕ) : ℝ) / k) := by
    rw [A, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ioc] at hk
    rw [div_cast m k hk.1]; ring
  have hNmem : N ∈ Ioc 0 N := by simp; omega
  have hc : ∑ k ∈ Ioc 0 N, cM N k * (((m % k : ℕ) : ℝ) / k) =
      ∑ k ∈ Ioc 0 N, (μ k : ℝ) * (((m % k : ℕ) : ℝ) / k) - N * A N * (((m % N : ℕ) : ℝ) / N) := by
    unfold cM
    simp_rw [sub_mul, sum_sub_distrib, ite_mul, zero_mul]
    rw [sum_ite_eq' (Ioc 0 N) N, if_pos hNmem]
  simp only [B, Bf, hs, hc, div_cast m N (by omega)]
  field_simp
  ring

/-! ## Janelas de sequências periódicas -/

theorem soma_desloca (f : ℕ → ℝ) (p : ℕ) (hf : ∀ r, f (r + p) = f r) (X : ℕ) :
    ∑ i ∈ range p, f (X + i) = ∑ i ∈ range p, f i := by
  induction X with
  | zero => simp
  | succ X ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [← ih]
    have e : ∀ i, X + 1 + i = X + (i + 1) := fun i => by ring
    simp_rw [e]
    rw [sum_range_succ (fun i => f (X + (i + 1))) p', sum_range_succ' (fun i => f (X + i)) p',
      hf X, add_zero]

/-- **Janela periódica**: `f` `p`-periódica, de média zero e `|f| ≤ M` ⇒ `|Σ_{i<H} f(X+i)| ≤ p·M`. -/
theorem janela_periodica (f : ℕ → ℝ) (p : ℕ) (hp : 0 < p) (hf : ∀ r, f (r + p) = f r)
    (h0 : ∑ r ∈ range p, f r = 0) (M : ℝ) (hM : ∀ r, |f r| ≤ M) (X H : ℕ) :
    |∑ i ∈ range H, f (X + i)| ≤ p * M := by
  have hg : ∀ r, f (X + (r + p)) = f (X + r) := fun r => by rw [← add_assoc, hf]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [← Nat.div_add_mod H p, sum_range_add]
  have h1 : ∑ i ∈ range (p * (H / p)), f (X + i) = 0 := by
    rw [soma_periodica (fun i => f (X + i)) p (H / p) hg, soma_desloca f p hf X, h0, mul_zero]
  rw [h1, zero_add]
  calc |∑ i ∈ range (H % p), f (X + (p * (H / p) + i))|
      ≤ ∑ i ∈ range (H % p), |f (X + (p * (H / p) + i))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (H % p), M := sum_le_sum fun i _ => hM _
    _ = ((H % p : ℕ) : ℝ) * M := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ p * M := by
        apply mul_le_mul_of_nonneg_right _ hM0
        exact_mod_cast (Nat.mod_lt H hp).le

theorem serra_abs_le (k r : ℕ) (hk : 0 < k) : |serra k r| ≤ (k : ℝ) / 2 := by
  unfold serra
  have h1 : ((r % k : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.mod_lt r hk
  have h0 : (0 : ℝ) ≤ ((r % k : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

/-! ## Discrepância -/

/-- `G(a,b) = (mdc(a,b)² − 1)/12`, a covariância de Franel não normalizada. -/
noncomputable def G (a b : ℕ) : ℝ := (((Nat.gcd a b : ℕ) : ℝ) ^ 2 - 1) / 12

/-- Constante de discrepância `C = |B̄| Σ k|c_k| + (1/3) Σ_{a,b} |c_a||c_b| mmc(a,b)`. -/
noncomputable def Cdisc (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  |Bbar c N| * ∑ k ∈ Ioc 0 N, (k : ℝ) * |c k| +
    (1 / 3) * ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, |c a| * |c b| * (Nat.lcm a b : ℝ)

theorem Bf_sq_sub (c : ℕ → ℝ) (N m : ℕ) :
    Bf c N m ^ 2 - (Bbar c N ^ 2 + V c N) =
      2 * Bbar c N * ∑ k ∈ Ioc 0 N, (c k / k) * serra k m +
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, (c a / a) * (c b / b) * (serra a m * serra b m - G a b) := by
  rw [Bf_serra]
  have hsq : (∑ k ∈ Ioc 0 N, (c k / k) * serra k m) ^ 2 =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, (c a / a) * (c b / b) * (serra a m * serra b m) := by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hV : V c N = ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, (c a / a) * (c b / b) * G a b := by
    unfold V G
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  rw [add_sq, hsq, hV]
  simp_rw [mul_sub, sum_sub_distrib]
  ring

theorem G_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : 0 ≤ G a b ∧ G a b ≤ (a : ℝ) * b / 12 := by
  unfold G
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have h1 : (1 : ℝ) ≤ ((Nat.gcd a b : ℕ) : ℝ) := by exact_mod_cast hg
  have h2 : ((Nat.gcd a b : ℕ) : ℝ) ≤ a := by exact_mod_cast Nat.gcd_le_left b ha
  have h3 : ((Nat.gcd a b : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.gcd_le_right a hb
  constructor
  · nlinarith
  · nlinarith

/-- **Discrepância limitada**: para todo `X` e `H`,
`|Σ_{i<H} (B(X+i)² − (B̄² + V))| ≤ C`. -/
theorem discrepancia (c : ℕ → ℝ) (N X H : ℕ) :
    |∑ i ∈ range H, (Bf c N (X + i) ^ 2 - (Bbar c N ^ 2 + V c N))| ≤ Cdisc c N := by
  have hdec : ∑ i ∈ range H, (Bf c N (X + i) ^ 2 - (Bbar c N ^ 2 + V c N)) =
      2 * Bbar c N * ∑ k ∈ Ioc 0 N, (c k / k) * ∑ i ∈ range H, serra k (X + i) +
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, (c a / a) * (c b / b) *
        ∑ i ∈ range H, (serra a (X + i) * serra b (X + i) - G a b) := by
    simp_rw [Bf_sq_sub]
    rw [sum_add_distrib]
    congr 1
    · rw [← mul_sum]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
    · rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
  rw [hdec]
  unfold Cdisc
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- parte linear
    calc |2 * Bbar c N * ∑ k ∈ Ioc 0 N, (c k / k) * ∑ i ∈ range H, serra k (X + i)|
        = 2 * |Bbar c N| * |∑ k ∈ Ioc 0 N, (c k / k) * ∑ i ∈ range H, serra k (X + i)| := by
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * |Bbar c N| * ∑ k ∈ Ioc 0 N, |(c k / k) * ∑ i ∈ range H, serra k (X + i)| := by
          gcongr; exact abs_sum_le_sum_abs _ _
      _ ≤ 2 * |Bbar c N| * ∑ k ∈ Ioc 0 N, |c k| * ((k : ℝ) / 2) := by
          gcongr with k hk
          have hk0 := (mem_Ioc.mp hk).1
          have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
          have hW := janela_periodica (serra k) k hk0 (serra_periodica k) (soma_serra_periodo k)
            ((k : ℝ) / 2) (fun r => serra_abs_le k r hk0) X H
          rw [abs_mul, abs_div, abs_of_pos hkR]
          calc |c k| / k * |∑ i ∈ range H, serra k (X + i)| ≤ |c k| / k * (k * (k / 2)) := by
                gcongr
            _ = |c k| * ((k : ℝ) / k) * (k / 2) := by ring
            _ = |c k| * ((k : ℝ) / 2) := by rw [div_self hkR.ne', mul_one]
      _ = |Bbar c N| * ∑ k ∈ Ioc 0 N, (k : ℝ) * |c k| := by
          rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by ring
  · -- parte quadrática
    calc |∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, (c a / a) * (c b / b) *
          ∑ i ∈ range H, (serra a (X + i) * serra b (X + i) - G a b)|
        ≤ ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, |(c a / a) * (c b / b) *
          ∑ i ∈ range H, (serra a (X + i) * serra b (X + i) - G a b)| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, 1 / 3 * (|c a| * |c b| * (Nat.lcm a b : ℝ)) := by
          gcongr with a ha b hb
          have ha0 := (mem_Ioc.mp ha).1
          have hb0 := (mem_Ioc.mp hb).1
          have haR : (0 : ℝ) < a := by exact_mod_cast ha0
          have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
          set l := Nat.lcm a b with hl
          have hl0 : 0 < l := Nat.lcm_pos ha0 hb0
          have hper : ∀ r, serra a (r + l) * serra b (r + l) - G a b =
              serra a r * serra b r - G a b := by
            intro r
            obtain ⟨u, hu⟩ : a ∣ l := Nat.dvd_lcm_left a b
            obtain ⟨v, hv⟩ : b ∣ l := Nat.dvd_lcm_right a b
            rw [hu, serra_multiplo, ← hu, hv, serra_multiplo]
          have h0 : ∑ r ∈ range l, (serra a r * serra b r - G a b) = 0 := by
            rw [sum_sub_distrib, soma_produto_multiplo a b l ha0 hb0 (dvd_refl _), sum_const,
              card_range, nsmul_eq_mul]
            unfold G; ring
          have hM : ∀ r, |serra a r * serra b r - G a b| ≤ (a : ℝ) * b / 3 := by
            intro r
            have h1 := serra_abs_le a r ha0
            have h2 := serra_abs_le b r hb0
            obtain ⟨hG0, hG1⟩ := G_le a b ha0 hb0
            have hab : |serra a r * serra b r| ≤ (a : ℝ) / 2 * (b / 2) := by
              rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            calc |serra a r * serra b r - G a b| ≤ |serra a r * serra b r| + |G a b| :=
                  abs_sub _ _
              _ ≤ (a : ℝ) / 2 * (b / 2) + (a : ℝ) * b / 12 := by
                  rw [abs_of_nonneg hG0]; exact add_le_add hab hG1
              _ = (a : ℝ) * b / 3 := by ring
          have hW := janela_periodica (fun r => serra a r * serra b r - G a b) l hl0 hper h0
            ((a : ℝ) * b / 3) hM X H
          rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos haR, abs_of_pos hbR]
          calc |c a| / a * (|c b| / b) *
                |∑ i ∈ range H, (serra a (X + i) * serra b (X + i) - G a b)|
              ≤ |c a| / a * (|c b| / b) * (l * (a * b / 3)) := by gcongr
            _ = 1 / 3 * (|c a| * |c b| * (l : ℝ)) * ((a : ℝ) / a) * ((b : ℝ) / b) := by ring
            _ = 1 / 3 * (|c a| * |c b| * (l : ℝ)) := by
                rw [div_self haR.ne', div_self hbR.ne', mul_one, mul_one]
      _ = 1 / 3 * ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, |c a| * |c b| * (Nat.lcm a b : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [mul_sum]

/-! ## Cauda por Abel -/

theorem abel_identidade (b w : ℕ → ℝ) (H : ℕ) :
    ∑ i ∈ range H, b i * w i = (∑ i ∈ range H, b i) * w H +
      ∑ i ∈ range H, (∑ j ∈ range (i + 1), b j) * (w i - w (i + 1)) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (∑ j ∈ range (i + 1), b j) * (w i - w (i + 1))),
      sum_range_succ b]
    ring

theorem abel_cota (b w : ℕ → ℝ) (C : ℝ) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (hS : ∀ H, |∑ i ∈ range H, b i| ≤ C) (H : ℕ) :
    |∑ i ∈ range H, b i * w i| ≤ C * w 0 := by
  rw [abel_identidade]
  have htel : ∑ i ∈ range H, (w i - w (i + 1)) = w 0 - w H := by
    induction H with
    | zero => simp
    | succ H ih => rw [sum_range_succ, ih]; ring
  have h1 : |(∑ i ∈ range H, b i) * w H| ≤ C * w H := by
    rw [abs_mul, abs_of_nonneg (hw0 H)]; exact mul_le_mul_of_nonneg_right (hS H) (hw0 H)
  have h2 : |∑ i ∈ range H, (∑ j ∈ range (i + 1), b j) * (w i - w (i + 1))| ≤
      C * (w 0 - w H) := by
    rw [← htel, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have hd : 0 ≤ w i - w (i + 1) := sub_nonneg.mpr (hw (Nat.le_succ i))
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right (hS (i + 1)) hd
  calc _ ≤ |(∑ i ∈ range H, b i) * w H| +
        |∑ i ∈ range H, (∑ j ∈ range (i + 1), b j) * (w i - w (i + 1))| := abs_add_le _ _
    _ ≤ C * w H + C * (w 0 - w H) := add_le_add h1 h2
    _ = C * w 0 := by ring

/-- Peso `1/(m(m+1))` em `m = X + i`. -/
noncomputable def peso (X i : ℕ) : ℝ := 1 / (((X + i : ℕ) : ℝ) * ((X + i : ℕ) + 1))

theorem peso_antitone (X : ℕ) (hX : 1 ≤ X) : Antitone (peso X) := by
  intro i j hij
  unfold peso
  have h1 : (0 : ℝ) < ((X + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < X + i)
  have h2 : ((X + i : ℕ) : ℝ) ≤ ((X + j : ℕ) : ℝ) := by exact_mod_cast (by omega : X + i ≤ X + j)
  gcongr

theorem peso_nonneg (X i : ℕ) : 0 ≤ peso X i := by unfold peso; positivity

theorem soma_peso (X H : ℕ) (hX : 1 ≤ X) :
    ∑ i ∈ range H, peso X i = 1 / (X : ℝ) - 1 / ((X + H : ℕ) : ℝ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, ih]
    unfold peso
    have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    have h2 : (X : ℝ) + H ≠ 0 := by positivity
    have h3 : (X : ℝ) + H + 1 ≠ 0 := by positivity
    have h4 : (X : ℝ) + (H + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- **Cauda exata**: para todo `X ≥ 1` e todo `H`,
`|Σ_{i<H} B(X+i)²/((X+i)(X+i+1)) − 𝒬·(1/X − 1/(X+H))| ≤ C/(X(X+1))`, com `𝒬 = B̄² + V`. -/
theorem cauda_exata (c : ℕ → ℝ) (N X H : ℕ) (hX : 1 ≤ X) :
    |∑ i ∈ range H, Bf c N (X + i) ^ 2 * peso X i -
      (Bbar c N ^ 2 + V c N) * (1 / (X : ℝ) - 1 / ((X + H : ℕ) : ℝ))| ≤
      Cdisc c N / ((X : ℝ) * (X + 1)) := by
  rw [← soma_peso X H hX, mul_sum, ← sum_sub_distrib]
  have e : ∀ i ∈ range H, Bf c N (X + i) ^ 2 * peso X i - (Bbar c N ^ 2 + V c N) * peso X i =
      (Bf c N (X + i) ^ 2 - (Bbar c N ^ 2 + V c N)) * peso X i := fun i _ => by ring
  rw [sum_congr rfl e]
  have := abel_cota (fun i => Bf c N (X + i) ^ 2 - (Bbar c N ^ 2 + V c N)) (peso X) (Cdisc c N)
    (peso_antitone X hX) (peso_nonneg X) (fun H => discrepancia c N X H) H
  have hw0 : peso X 0 = 1 / ((X : ℝ) * (X + 1)) := by simp [peso]
  rw [hw0] at this
  simpa [div_eq_mul_inv] using this

/-- **Truncamento**: `|B| ≤ K = 1 + Σ|c_k|`, logo `Σ_{i<H} B(X+i)² peso ≤ K²/X`. -/
theorem Bf_abs_le (c : ℕ → ℝ) (N m : ℕ) : |Bf c N m| ≤ 1 + ∑ k ∈ Ioc 0 N, |c k| := by
  unfold Bf
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  gcongr
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  have hk0 : 0 < k := (mem_Ioc.mp hk).1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have h1 : ((m % k : ℕ) : ℝ) / k ≤ 1 := by
    rw [div_le_one hkR]; exact_mod_cast (Nat.mod_lt m hk0).le
  have h0 : 0 ≤ ((m % k : ℕ) : ℝ) / k := by positivity
  rw [abs_mul, abs_of_nonneg h0]
  calc |c k| * (((m % k : ℕ) : ℝ) / k) ≤ |c k| * 1 := by gcongr
    _ = |c k| := mul_one _

theorem truncamento (c : ℕ → ℝ) (N X H : ℕ) (hX : 1 ≤ X) :
    ∑ i ∈ range H, Bf c N (X + i) ^ 2 * peso X i ≤ (1 + ∑ k ∈ Ioc 0 N, |c k|) ^ 2 / X := by
  have hK : ∀ i ∈ range H, Bf c N (X + i) ^ 2 * peso X i ≤
      (1 + ∑ k ∈ Ioc 0 N, |c k|) ^ 2 * peso X i := by
    intro i _
    apply mul_le_mul_of_nonneg_right _ (peso_nonneg X i)
    have := Bf_abs_le c N (X + i)
    have h0 : 0 ≤ |Bf c N (X + i)| := abs_nonneg _
    rw [← sq_abs]
    exact pow_le_pow_left₀ h0 this 2
  refine (sum_le_sum hK).trans ?_
  rw [← mul_sum, soma_peso X H hX]
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 : 0 ≤ 1 / ((X + H : ℕ) : ℝ) := by positivity
  have h2 : 0 ≤ (1 + ∑ k ∈ Ioc 0 N, |c k|) ^ 2 := sq_nonneg _
  have h3 : 1 / (X : ℝ) - 1 / ((X + H : ℕ) : ℝ) ≤ 1 / X := by linarith
  calc (1 + ∑ k ∈ Ioc 0 N, |c k|) ^ 2 * (1 / (X : ℝ) - 1 / ((X + H : ℕ) : ℝ))
      ≤ (1 + ∑ k ∈ Ioc 0 N, |c k|) ^ 2 * (1 / X) := mul_le_mul_of_nonneg_left h3 h2
    _ = (1 + ∑ k ∈ Ioc 0 N, |c k|) ^ 2 / X := by ring

end ATK.EnergiaFranel

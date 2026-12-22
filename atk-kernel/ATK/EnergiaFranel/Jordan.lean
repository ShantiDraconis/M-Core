import ATK.EnergiaFranel.Franel

/-!
# Energia periódica exata do resíduo de Möbius corrigido — parte 2: Jordan e energia

* `J2`, `soma_J2`: totiente de Jordan de ordem 2, `Σ_{d∣n} J₂(d) = n²`.
* `J2_ge`: **`4·J₂(n) ≥ n²`** (cota elementar exata, sem `π`).
* `mdc_sq_sub_one`: `mdc(a,b)² − 1 = Σ_{1<d≤N, d∣a, d∣b} J₂(d)`.
* `soma_produto_multiplo`: `Σ_{r<L} s_a(r) s_b(r) = L (mdc(a,b)² − 1)/12` se `mmc(a,b) ∣ L`.
* `energia_periodica`: **`Σ_{r<L} B(r)² = L·(B̄² + V)`** para todo múltiplo comum `L` de `1, …, N`,
  com `V = (1/12) Σ_{a,b} (c_a/a)(c_b/b)(mdc(a,b)² − 1)`.
* `variancia_jordan`: **`V = (1/12) Σ_{1<d≤N} J₂(d) (Σ_{k≤N, d∣k} c_k/k)²`** (sem matriz).
* `variancia_moebius_ge`: para os coeficientes de Möbius corrigidos,
  **`V_N ≥ (1/48)·#{d : N/2 < d < N, d livre de quadrados}`**.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ATK.EnergiaFranel

/-! ## Totiente de Jordan de ordem 2 -/

/-- `J₂(n) = Σ_{de = n} μ(d) e²`. -/
def J2 (n : ℕ) : ℤ := ∑ x ∈ n.divisorsAntidiagonal, μ x.1 * (x.2 : ℤ) ^ 2

theorem soma_J2 {n : ℕ} (hn : 0 < n) : ∑ d ∈ n.divisors, J2 d = (n : ℤ) ^ 2 := by
  have h := (sum_eq_iff_sum_smul_moebius_eq (f := J2) (g := fun n => (n : ℤ) ^ 2)).mpr
    (fun m _ => by simp only [J2, smul_eq_mul])
  exact h n hn

theorem J2_one : J2 1 = 1 := by simp [J2, Nat.divisorsAntidiagonal_one]

theorem J2_divisores (n : ℕ) :
    (J2 n : ℝ) = ∑ e ∈ n.divisors, (μ e : ℝ) * (((n / e : ℕ) : ℝ)) ^ 2 := by
  unfold J2
  rw [Nat.sum_divisorsAntidiagonal (fun a b => μ a * (b : ℤ) ^ 2)]
  push_cast
  rfl

/-- `Σ_{1<e≤n} 1/e² ≤ 3/4 − 1/n` para `n ≥ 2`. -/
theorem soma_inv_quad (n : ℕ) (hn : 2 ≤ n) :
    ∑ e ∈ Ioc 1 n, (1 : ℝ) / (e : ℝ) ^ 2 ≤ 3 / 4 - 1 / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [show Ioc 1 2 = {2} from rfl]
  | succ n hn ih =>
    rw [sum_Ioc_succ_top (by omega : 1 ≤ n)]
    have h1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have key : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / n - 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- **`4·J₂(n) ≥ n²`** para `n ≥ 1`. -/
theorem J2_ge {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ^ 2 ≤ 4 * (J2 n : ℝ) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this; rw [J2_one]; norm_num
  have hn0 : n ≠ 0 := by omega
  have h1mem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩
  rw [J2_divisores, ← add_sum_erase _ _ h1mem]
  simp only [moebius_apply_one, Int.cast_one, Nat.div_one, one_mul]
  -- cada termo com `e ≠ 1` é `≥ −n²/e²`
  have hterm : ∀ e ∈ n.divisors.erase 1,
      -((n : ℝ) ^ 2 * (1 / (e : ℝ) ^ 2)) ≤ (μ e : ℝ) * (((n / e : ℕ) : ℝ)) ^ 2 := by
    intro e he
    have he' := (mem_erase.mp he).2
    have hdvd : e ∣ n := (Nat.mem_divisors.mp he').1
    have he0 : 0 < e := Nat.pos_of_mem_divisors he'
    have hcast : ((n / e : ℕ) : ℝ) = (n : ℝ) / e := by
      have h := Nat.div_mul_cancel hdvd
      have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he0.ne'
      rw [eq_div_iff heR]; exact_mod_cast h
    rw [hcast]
    have hmu : -1 ≤ (μ e : ℝ) := by
      have := abs_moebius_le_one (n := e)
      have h2 : (-1 : ℤ) ≤ μ e := by rw [abs_le] at this; exact this.1
      exact_mod_cast h2
    have heR : (0 : ℝ) < e := by exact_mod_cast he0
    have hsq : (0 : ℝ) ≤ ((n : ℝ) / e) ^ 2 := sq_nonneg _
    have : (n : ℝ) ^ 2 * (1 / (e : ℝ) ^ 2) = ((n : ℝ) / e) ^ 2 := by field_simp
    rw [this]
    nlinarith
  have hsub : n.divisors.erase 1 ⊆ Ioc 1 n := by
    intro e he
    have he' := (mem_erase.mp he)
    rw [mem_Ioc]
    exact ⟨by have := Nat.pos_of_mem_divisors he'.2; omega, Nat.divisor_le he'.2⟩
  have hsum : ∑ e ∈ n.divisors.erase 1, (1 : ℝ) / (e : ℝ) ^ 2 ≤ 3 / 4 - 1 / n :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (soma_inv_quad n h)
  have hlow := sum_le_sum hterm
  rw [sum_neg_distrib, ← mul_sum] at hlow
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : (n : ℝ) ^ 2 * ∑ e ∈ n.divisors.erase 1, (1 : ℝ) / (e : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (3 / 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (0 : ℝ) ≤ 1 / n := by positivity
    linarith
  nlinarith

theorem J2_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (J2 n : ℝ) := by
  have := J2_ge hn
  have : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  linarith

/-- `mdc(a,b)² − 1 = Σ_{1<d≤N, d∣a ∧ d∣b} J₂(d)` para `1 ≤ a, b ≤ N`. -/
theorem mdc_sq_sub_one {N a b : ℕ} (ha : a ∈ Ioc 0 N) (hb : b ∈ Ioc 0 N) :
    (((Nat.gcd a b : ℕ) : ℝ) ^ 2 - 1) =
      ∑ d ∈ Ioc 1 N, if d ∣ a ∧ d ∣ b then (J2 d : ℝ) else 0 := by
  rw [mem_Ioc] at ha hb
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha.1
  have h1 : 1 ∈ (Nat.gcd a b).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hg.ne'⟩
  have hJ := soma_J2 hg
  rw [← add_sum_erase _ _ h1, J2_one] at hJ
  have hset : (Nat.gcd a b).divisors.erase 1 = (Ioc 1 N).filter (fun d => d ∣ a ∧ d ∣ b) := by
    ext d
    simp only [mem_erase, Nat.mem_divisors, mem_filter, mem_Ioc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨hd1, ⟨hda, hdb⟩, _⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hda ha.1
      exact ⟨⟨by omega, (Nat.le_of_dvd ha.1 hda).trans ha.2⟩, hda, hdb⟩
    · rintro ⟨⟨hd1, _⟩, hda, hdb⟩
      exact ⟨by omega, ⟨hda, hdb⟩, hg.ne'⟩
  rw [← sum_filter, ← hset]
  have h2 : (∑ d ∈ (Nat.gcd a b).divisors.erase 1, J2 d : ℤ) = ((Nat.gcd a b : ℕ) : ℤ) ^ 2 - 1 := by
    linarith
  have h3 : (∑ d ∈ (Nat.gcd a b).divisors.erase 1, (J2 d : ℝ)) =
      ((∑ d ∈ (Nat.gcd a b).divisors.erase 1, J2 d : ℤ) : ℝ) := by push_cast; rfl
  rw [h3, h2]; push_cast; ring

/-! ## Somas de produtos de serras sobre múltiplos do período -/

theorem serra_multiplo (k r t : ℕ) : serra k (r + k * t) = serra k r := by
  unfold serra; rw [Nat.add_mul_mod_self_left]

theorem soma_produto_multiplo (a b L : ℕ) (ha : 0 < a) (hb : 0 < b) (hL : Nat.lcm a b ∣ L) :
    ∑ r ∈ range L, serra a r * serra b r = (L : ℝ) * (((Nat.gcd a b : ℕ) : ℝ) ^ 2 - 1) / 12 := by
  set l := Nat.lcm a b with hl
  set g := Nat.gcd a b with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hl0 : 0 < l := Nat.lcm_pos ha hb
  have hper : ∀ r, serra a (r + l) * serra b (r + l) = serra a r * serra b r := by
    intro r
    obtain ⟨u, hu⟩ : a ∣ l := Nat.dvd_lcm_left a b
    obtain ⟨v, hv⟩ : b ∣ l := Nat.dvd_lcm_right a b
    rw [hu, serra_multiplo, ← hu, hv, serra_multiplo]
  -- soma num período mmc
  have hab : a * b = l * g := by rw [hl, hgdef, mul_comm (Nat.lcm a b), Nat.gcd_mul_lcm]
  have hF := franel a b ha hb
  rw [hab, soma_periodica _ l g hper] at hF
  have hP : ∑ r ∈ range l, serra a r * serra b r = (l : ℝ) * (((g : ℕ) : ℝ) ^ 2 - 1) / 12 := by
    have hgR : (0 : ℝ) < g := by exact_mod_cast hg
    have habR : (a : ℝ) * b = l * g := by exact_mod_cast hab
    rw [habR] at hF
    apply mul_left_cancel₀ hgR.ne'
    rw [hF]; ring
  obtain ⟨m, hm⟩ := hL
  rw [hm, soma_periodica _ l m hper, hP]
  push_cast
  ring

/-! ## A energia periódica exata -/

/-- Resíduo na forma fracionária, para coeficientes `c` em `1..N`:
`B(r) = 1 + Σ_{k≤N} c_k {r/k}` (`ATK.ResiduoMoebius.B_frac`). -/
noncomputable def Bf (c : ℕ → ℝ) (N r : ℕ) : ℝ :=
  1 + ∑ k ∈ Ioc 0 N, c k * (((r % k : ℕ) : ℝ) / k)

/-- Média periódica `B̄ = 1 + Σ c_k (k − 1)/(2k)`. -/
noncomputable def Bbar (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  1 + ∑ k ∈ Ioc 0 N, c k * (((k : ℝ) - 1) / (2 * k))

/-- Variância periódica (forma matricial de Franel). -/
noncomputable def V (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / 12) * ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
    (c a / a) * (c b / b) * (((Nat.gcd a b : ℕ) : ℝ) ^ 2 - 1)

theorem Bf_serra (c : ℕ → ℝ) (N r : ℕ) :
    Bf c N r = Bbar c N + ∑ k ∈ Ioc 0 N, (c k / k) * serra k r := by
  unfold Bf Bbar serra
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hk).1.ne'
  field_simp
  ring

/-- **Energia periódica exata**: para todo múltiplo comum `L > 0` de `1, …, N`,
`Σ_{r<L} B(r)² = L·(B̄² + V)`. -/
theorem energia_periodica (c : ℕ → ℝ) (N L : ℕ) (hL : ∀ k ∈ Ioc 0 N, k ∣ L) :
    ∑ r ∈ range L, Bf c N r ^ 2 = (L : ℝ) * (Bbar c N ^ 2 + V c N) := by
  have hexp : ∀ r, Bf c N r ^ 2 = Bbar c N ^ 2 +
      2 * Bbar c N * ∑ k ∈ Ioc 0 N, (c k / k) * serra k r +
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, (c a / a) * (c b / b) * (serra a r * serra b r) := by
    intro r
    rw [Bf_serra]
    have hsq : (∑ k ∈ Ioc 0 N, (c k / k) * serra k r) ^ 2 =
        ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, (c a / a) * (c b / b) * (serra a r * serra b r) := by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [add_sq, hsq]
  simp_rw [hexp]
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have hlin : ∑ r ∈ range L, 2 * Bbar c N * ∑ k ∈ Ioc 0 N, (c k / k) * serra k r = 0 := by
    rw [← mul_sum, sum_comm]
    have : ∀ k ∈ Ioc 0 N, ∑ r ∈ range L, (c k / k) * serra k r = 0 := by
      intro k hk
      obtain ⟨m, hm⟩ := hL k hk
      rw [← mul_sum, hm, soma_serra_multiplo, mul_zero]
    rw [sum_eq_zero this, mul_zero]
  have hquad : ∑ r ∈ range L, ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
      (c a / a) * (c b / b) * (serra a r * serra b r) = (L : ℝ) * V c N := by
    have hab : ∀ a ∈ Ioc 0 N, ∀ b ∈ Ioc 0 N,
        ∑ r ∈ range L, (c a / a) * (c b / b) * (serra a r * serra b r) =
          ((L : ℝ) * (1 / 12)) * ((c a / a) * (c b / b) * (((Nat.gcd a b : ℕ) : ℝ) ^ 2 - 1)) := by
      intro a ha b hb
      rw [← mul_sum, soma_produto_multiplo a b L (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).1
        (Nat.lcm_dvd (hL a ha) (hL b hb))]
      ring
    rw [sum_comm]
    simp_rw [sum_comm (s := range L)]
    rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => hab a ha b hb]
    unfold V
    simp_rw [← mul_sum]
    ring
  rw [hlin, hquad]
  ring

/-- **Variância pela convolução de Jordan** (sem a matriz de covariâncias):
`V = (1/12) Σ_{1<d≤N} J₂(d) (Σ_{k≤N, d∣k} c_k/k)²`. -/
theorem variancia_jordan (c : ℕ → ℝ) (N : ℕ) :
    V c N = (1 / 12) * ∑ d ∈ Ioc 1 N, (J2 d : ℝ) *
      (∑ k ∈ (Ioc 0 N).filter (fun k => d ∣ k), c k / k) ^ 2 := by
  unfold V
  congr 1
  have h1 : ∀ a ∈ Ioc 0 N, ∀ b ∈ Ioc 0 N,
      (c a / a) * (c b / b) * (((Nat.gcd a b : ℕ) : ℝ) ^ 2 - 1) =
        ∑ d ∈ Ioc 1 N, (J2 d : ℝ) * ((if d ∣ a then c a / a else 0) *
          (if d ∣ b then c b / b else 0)) := by
    intro a ha b hb
    rw [mdc_sq_sub_one ha hb, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    by_cases hda : d ∣ a <;> by_cases hdb : d ∣ b <;> simp [hda, hdb] <;> ring
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => h1 a ha b hb]
  simp_rw [sum_comm (s := Ioc 0 N) (t := Ioc 1 N)]
  refine sum_congr rfl fun d _ => ?_
  rw [sq, sum_filter, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]

/-! ## Os coeficientes de Möbius corrigidos -/

/-- `A_N = Σ_{k≤N} μ(k)/k` (o mesmo de `ATK.ResiduoMoebius.A`). -/
noncomputable def A (N : ℕ) : ℝ := ∑ k ∈ Ioc 0 N, (μ k : ℝ) / k

/-- `c_k = μ(k) − N·A_N·𝟙_{k=N}`. -/
noncomputable def cM (N k : ℕ) : ℝ := (μ k : ℝ) - if k = N then N * A N else 0

theorem multiplos_alto {N d : ℕ} (h1 : N < 2 * d) (hd : d ≤ N) :
    (Ioc 0 N).filter (fun k => d ∣ k) = {d} := by
  ext k
  simp only [mem_filter, mem_Ioc, mem_singleton]
  constructor
  · rintro ⟨⟨hk0, hkN⟩, t, rfl⟩
    rcases t with _ | _ | t
    · simp at hk0
    · simp
    · nlinarith
  · rintro rfl
    exact ⟨⟨by omega, hd⟩, dvd_refl _⟩

/-- **Cota inferior linear da variância periódica** (exata, sem `π` e sem RH):
`V_N ≥ (1/48)·#{d : N/2 < d < N, d livre de quadrados}`. -/
theorem variancia_moebius_ge (N : ℕ) :
    (1 / 48 : ℝ) * (((Ioc 1 N).filter (fun d => N < 2 * d ∧ d < N ∧ Squarefree d)).card : ℝ) ≤
      V (cM N) N := by
  rw [variancia_jordan]
  have hnn : ∀ d ∈ Ioc 1 N, 0 ≤ (J2 d : ℝ) *
      (∑ k ∈ (Ioc 0 N).filter (fun k => d ∣ k), cM N k / k) ^ 2 := by
    intro d hd
    exact mul_nonneg (J2_pos (by have := (mem_Ioc.mp hd).1; omega)).le (sq_nonneg _)
  set D := (Ioc 1 N).filter (fun d => N < 2 * d ∧ d < N) with hDdef
  have hsub : D ⊆ Ioc 1 N := filter_subset _ _
  have hle := sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ => hnn d hd)
  have hD : ∀ d ∈ D, (if Squarefree d then (1 / 4 : ℝ) else 0) ≤ (J2 d : ℝ) *
      (∑ k ∈ (Ioc 0 N).filter (fun k => d ∣ k), cM N k / k) ^ 2 := by
    intro d hd
    simp only [hDdef, mem_filter, mem_Ioc] at hd
    obtain ⟨⟨hd1, hdN⟩, h2, hlt⟩ := hd
    rw [multiplos_alto h2 hdN, sum_singleton]
    have hne : d ≠ N := by omega
    simp only [cM, hne, ite_false, sub_zero]
    have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hJ := J2_ge (n := d) (by omega)
    have hsq : ((μ d : ℝ) / d) ^ 2 = ((μ d : ℝ)) ^ 2 / (d : ℝ) ^ 2 := by rw [div_pow]
    rw [hsq]
    have hmu2 : ((μ d : ℝ)) ^ 2 = if Squarefree d then 1 else 0 := by
      have := moebius_sq (n := d)
      split_ifs with h <;> simp only [h, ite_true, ite_false] at this <;> exact_mod_cast this
    rw [hmu2]
    split_ifs with h
    · rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    · simp
  have hcount : (1 / 4 : ℝ) * ((D.filter (fun d => Squarefree d)).card : ℝ) ≤
      ∑ d ∈ D, (J2 d : ℝ) * (∑ k ∈ (Ioc 0 N).filter (fun k => d ∣ k), cM N k / k) ^ 2 := by
    calc (1 / 4 : ℝ) * ((D.filter (fun d => Squarefree d)).card : ℝ)
        = ∑ d ∈ D, (if Squarefree d then (1 / 4 : ℝ) else 0) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum hD
  have hfilt : (Ioc 1 N).filter (fun d => N < 2 * d ∧ d < N ∧ Squarefree d) =
      D.filter (fun d => Squarefree d) := by
    rw [hDdef, filter_filter]
    exact filter_congr (fun d _ => by tauto)
  rw [hfilt]
  linarith

end ATK.EnergiaFranel

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Qify
import Mathlib.Tactic.GCongr

/-!
# Energia periódica exata do resíduo de Möbius corrigido — parte 1: Franel

* `soma_blocos`, `soma_periodica`: somas sobre períodos.
* `soma_serra_periodo`, `soma_serra_quad`: média zero e soma dos quadrados `k(k²−1)/12` da serra.
* `soma_mod_progressao`: `Σ_{q<b} ((a q + s) mod b) = b·(s mod d) + b(b − d)/2`, `d = mdc(a, b)`.
* `franel`: **`Σ_{r < ab} s_a(r) s_b(r) = ab·(mdc(a,b)² − 1)/12`** (identidade de Franel).
-/

open Finset

namespace ATK.EnergiaFranel

/-! ## Somas periódicas -/

theorem soma_blocos (f : ℕ → ℝ) (a b : ℕ) :
    ∑ r ∈ range (a * b), f r = ∑ q ∈ range b, ∑ s ∈ range a, f (a * q + s) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_add_one, sum_range_add, ih, sum_range_succ]

theorem periodica_iter (f : ℕ → ℝ) (p : ℕ) (hf : ∀ r, f (r + p) = f r) (q r : ℕ) :
    f (p * q + r) = f r := by
  induction q with
  | zero => simp
  | succ q ih => rw [show p * (q + 1) + r = (p * q + r) + p by ring, hf, ih]

theorem soma_periodica (f : ℕ → ℝ) (p m : ℕ) (hf : ∀ r, f (r + p) = f r) :
    ∑ r ∈ range (p * m), f r = m * ∑ r ∈ range p, f r := by
  rw [soma_blocos]
  simp_rw [periodica_iter f p hf]
  rw [sum_const, card_range, nsmul_eq_mul]

/-! ## A serra centrada -/

/-- Serra centrada não normalizada: `s_k(r) = (r mod k) − (k − 1)/2`; `{r/k} − (k−1)/(2k) = s_k(r)/k`. -/
noncomputable def serra (k r : ℕ) : ℝ := ((r % k : ℕ) : ℝ) - ((k : ℝ) - 1) / 2

theorem serra_periodica (k r : ℕ) : serra k (r + k) = serra k r := by
  unfold serra; rw [Nat.add_mod_right]

theorem serra_lt {k r : ℕ} (h : r < k) : serra k r = (r : ℝ) - ((k : ℝ) - 1) / 2 := by
  unfold serra; rw [Nat.mod_eq_of_lt h]

theorem serra_desloca (k q s : ℕ) : serra k (k * q + s) = serra k s := by
  unfold serra; rw [Nat.mul_add_mod]

theorem soma_id (k : ℕ) : ∑ r ∈ range k, (r : ℝ) = (k : ℝ) * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

theorem soma_quad (k : ℕ) :
    ∑ r ∈ range k, (r : ℝ) ^ 2 = (k : ℝ) * (k - 1) * (2 * k - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Média zero num período. -/
theorem soma_serra_periodo (k : ℕ) : ∑ r ∈ range k, serra k r = 0 := by
  rw [sum_congr rfl fun r hr => serra_lt (mem_range.mp hr), sum_sub_distrib, soma_id, sum_const,
    card_range, nsmul_eq_mul]
  ring

/-- Soma dos quadrados num período: `k(k² − 1)/12` (variância `(1 − k⁻²)/12` de `{r/k}`). -/
theorem soma_serra_quad (k : ℕ) :
    ∑ r ∈ range k, serra k r ^ 2 = (k : ℝ) * ((k : ℝ) ^ 2 - 1) / 12 := by
  have h : ∀ r ∈ range k,
      serra k r ^ 2 = (r : ℝ) ^ 2 - ((k : ℝ) - 1) * r + ((k : ℝ) - 1) ^ 2 / 4 := by
    intro r hr; rw [serra_lt (mem_range.mp hr)]; ring
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← mul_sum, soma_id, soma_quad, sum_const,
    card_range, nsmul_eq_mul]
  ring

/-- Média zero sobre qualquer múltiplo do período. -/
theorem soma_serra_multiplo (k m : ℕ) : ∑ r ∈ range (k * m), serra k r = 0 := by
  rw [soma_periodica (serra k) k m (serra_periodica k), soma_serra_periodo, mul_zero]

/-! ## Progressões módulo `b` -/

/-- `Σ_{q<b} ((a q + s) mod b) = b·(s mod d) + b(b − d)/2`, com `d = mdc(a, b)`. -/
theorem soma_mod_progressao (a b s : ℕ) (hb : 0 < b) :
    ∑ q ∈ range b, (((a * q + s) % b : ℕ) : ℝ) =
      (b : ℝ) * ((s % Nat.gcd a b : ℕ) : ℝ) + (b : ℝ) * ((b : ℝ) - Nat.gcd a b) / 2 := by
  set d := Nat.gcd a b with hd_def
  have hd : 0 < d := Nat.gcd_pos_of_pos_right a hb
  obtain ⟨a', ha⟩ : d ∣ a := Nat.gcd_dvd_left a b
  obtain ⟨b', hbb⟩ : d ∣ b := Nat.gcd_dvd_right a b
  have hb' : 0 < b' := by
    rcases Nat.eq_zero_or_pos b' with h | h
    · rw [h, mul_zero] at hbb; omega
    · exact h
  -- periodicidade em `q` com período `b'`
  have hper : ∀ q, (((a * (q + b') + s) % b : ℕ) : ℝ) = (((a * q + s) % b : ℕ) : ℝ) := by
    intro q
    have : a * (q + b') + s = (a * q + s) + a' * b := by rw [ha, hbb]; ring
    rw [this, Nat.add_mul_mod_self_right]
  have hsplit : ∑ q ∈ range b, (((a * q + s) % b : ℕ) : ℝ) =
      d * ∑ q ∈ range b', (((a * q + s) % b : ℕ) : ℝ) := by
    have hb2 : range b = range (b' * d) := by rw [hbb, mul_comm]
    rw [hb2]
    exact soma_periodica (fun q => (((a * q + s) % b : ℕ) : ℝ)) b' d hper
  -- a imagem de `q ↦ (a q + s) mod b` em `[0, b')` é `{s mod d + d j : j < b'}`
  set g : ℕ → ℕ := fun q => (a * q + s) % b with hg
  set h : ℕ → ℕ := fun j => s % d + d * j with hh
  have hcop : Nat.Coprime b' a' := by
    have := Nat.coprime_div_gcd_div_gcd (m := a) (n := b) hd
    rw [← hd_def] at this
    rw [show a / d = a' by rw [ha, Nat.mul_div_cancel_left _ hd],
      show b / d = b' by rw [hbb, Nat.mul_div_cancel_left _ hd]] at this
    exact this.symm
  have key : ∀ q₁ q₂, q₁ ≤ q₂ → q₂ < b' → g q₁ = g q₂ → q₁ = q₂ := by
    intro q₁ q₂ hle hq₂ heq
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h1 : (a * (q₁ + t) + s - (a * q₁ + s)) % b = 0 := Nat.sub_mod_eq_zero_of_mod_eq heq.symm
    rw [show a * (q₁ + t) + s = (a * q₁ + s) + a * t by ring, Nat.add_sub_cancel_left] at h1
    have h2 : d * b' ∣ d * (a' * t) := by
      rw [← hbb, show d * (a' * t) = a * t by rw [ha]; ring]
      exact Nat.dvd_of_mod_eq_zero h1
    have h3 : b' ∣ t := hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hd h2)
    have h4 : t = 0 := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    omega
  have hginj : Set.InjOn g (range b' : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [coe_range, Set.mem_Iio] at hq₁ hq₂
    rcases le_total q₁ q₂ with h | h
    · exact key q₁ q₂ h hq₂ heq
    · exact (key q₂ q₁ h hq₁ heq.symm).symm
  have hhinj : Set.InjOn h (range b' : Set ℕ) := by
    intro j₁ _ j₂ _ heq
    simp only [hh] at heq
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel heq)
  have hsub : (range b').image g ⊆ (range b').image h := by
    intro t ht
    rw [mem_image] at ht ⊢
    obtain ⟨q, _, rfl⟩ := ht
    refine ⟨g q / d, ?_, ?_⟩
    · rw [mem_range, Nat.div_lt_iff_lt_mul hd]
      have : g q < b := Nat.mod_lt _ hb
      rw [hbb] at this; linarith [mul_comm d b']
    · have hmod : g q % d = s % d := by
        simp only [hg]
        rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right a b)]
        rw [show a * q + s = s + d * (a' * q) by rw [ha]; ring, Nat.add_mul_mod_self_left]
      simp only [hh]
      rw [← hmod]
      have := Nat.div_add_mod (g q) d
      linarith
  have himg : (range b').image g = (range b').image h := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injOn hginj]
    exact (card_image_le).trans (by rw [card_range])
  have hsum : ∑ q ∈ range b', (((a * q + s) % b : ℕ) : ℝ) =
      ∑ j ∈ range b', ((s % d + d * j : ℕ) : ℝ) := by
    have e1 : ∑ q ∈ range b', (((a * q + s) % b : ℕ) : ℝ) =
        ∑ t ∈ (range b').image g, (t : ℝ) := (sum_image hginj).symm
    have e2 : ∑ j ∈ range b', ((s % d + d * j : ℕ) : ℝ) =
        ∑ t ∈ (range b').image h, (t : ℝ) := (sum_image hhinj).symm
    rw [e1, e2, himg]
  rw [hsplit, hsum]
  push_cast
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, soma_id]
  have hbR : (b : ℝ) = b' * d := by rw [hbb]; push_cast; ring
  rw [hbR]
  ring

/-- `Σ_{q<b} s_b(a q + s) = b · s_d(s)`, `d = mdc(a, b)`. -/
theorem soma_serra_progressao (a b s : ℕ) (hb : 0 < b) :
    ∑ q ∈ range b, serra b (a * q + s) = (b : ℝ) * serra (Nat.gcd a b) s := by
  unfold serra
  rw [sum_sub_distrib, soma_mod_progressao a b s hb, sum_const, card_range, nsmul_eq_mul]
  ring

/-- `Σ_{s < d a'} s_{d a'}(s) s_d(s) = d a' (d² − 1)/12`. -/
theorem soma_serra_divisor (d a' : ℕ) (hd : 0 < d) :
    ∑ s ∈ range (d * a'), serra (d * a') s * serra d s =
      ((d * a' : ℕ) : ℝ) * ((d : ℝ) ^ 2 - 1) / 12 := by
  rw [soma_blocos]
  have hin : ∀ u ∈ range a', ∑ v ∈ range d, serra (d * a') (d * u + v) * serra d (d * u + v) =
      (d : ℝ) * ((d : ℝ) ^ 2 - 1) / 12 := by
    intro u hu
    rw [mem_range] at hu
    have hterm : ∀ v ∈ range d, serra (d * a') (d * u + v) * serra d (d * u + v) =
        (d : ℝ) * ((u : ℝ) - ((a' : ℝ) - 1) / 2) * serra d v + serra d v ^ 2 := by
      intro v hv
      rw [mem_range] at hv
      have hlt : d * u + v < d * a' := by
        calc d * u + v < d * u + d := by omega
          _ = d * (u + 1) := by ring
          _ ≤ d * a' := Nat.mul_le_mul_left d hu
      rw [serra_lt hlt, serra_desloca, serra_lt hv]
      push_cast
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, soma_serra_periodo, soma_serra_quad]
    ring
  rw [sum_congr rfl hin, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **Identidade de Franel**: `Σ_{r < ab} s_a(r) s_b(r) = ab (mdc(a,b)² − 1)/12`.
Equivalentemente, `Cov({r/a}, {r/b}) = (mdc(a,b)² − 1)/(12ab)` sobre um período comum. -/
theorem franel (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∑ r ∈ range (a * b), serra a r * serra b r =
      (a : ℝ) * b * (((Nat.gcd a b : ℕ) : ℝ) ^ 2 - 1) / 12 := by
  rw [soma_blocos]
  have h1 : ∀ q ∈ range b, ∑ s ∈ range a, serra a (a * q + s) * serra b (a * q + s) =
      ∑ s ∈ range a, serra a s * serra b (a * q + s) := by
    intro q _
    exact sum_congr rfl fun s _ => by rw [serra_desloca]
  rw [sum_congr rfl h1, sum_comm]
  simp_rw [← mul_sum]
  simp_rw [soma_serra_progressao a b _ hb]
  set d := Nat.gcd a b with hd_def
  have hd : 0 < d := Nat.gcd_pos_of_pos_right a hb
  obtain ⟨a', ha'⟩ : d ∣ a := Nat.gcd_dvd_left a b
  have h2 : ∑ s ∈ range a, serra a s * ((b : ℝ) * serra d s) =
      (b : ℝ) * ∑ s ∈ range a, serra a s * serra d s := by
    rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  rw [h2]
  conv_lhs => rw [ha']
  rw [soma_serra_divisor d a' hd, ← ha']
  ring

end ATK.EnergiaFranel

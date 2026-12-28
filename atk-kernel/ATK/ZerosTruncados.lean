import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Zeros de truncações de ζ e a cauda

Decomposição `ζ(s) = P_N(s) + T_N(s)` com `P_N(s) = Σ_{n<N} (n+1)^{-s}` (soma parcial)
e `T_N := ζ - P_N` (cauda). Um zero de `P_N` só pode ser zero de `ζ` se a cauda também
se anular ali. Fora da faixa crítica `0 < Re s < 1` isso nunca acontece:

* `zeta_ne_zero_re_nonpos`: para `Re s ≤ 0`, `s ≠ 0` e `s` não trivial, `ζ s ≠ 0`.
* `zeroP2`: os zeros de `P₂(s) = 1 + 2^{-s}` estão todos no eixo imaginário
  (`s = (2k+1)πi / log 2`), e lá `ζ ≠ 0`; a cauda é o valor inteiro de `ζ`.
* `naoRH_iff`: `¬ RiemannHypothesis` equivale a existir um zero com `0 < Re s < 1`
  e `Re s ≠ 1/2`. É a forma exata da hipótese "existe zero fora da linha".
-/

open Complex
open scoped Real

namespace ATK.ZerosTruncados

/-- Fora da faixa crítica, à esquerda: `ζ` só se anula nos zeros triviais. -/
theorem zeta_ne_zero_re_nonpos {s : ℂ} (hre : s.re ≤ 0) (h0 : s ≠ 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : riemannZeta s ≠ 0 := by
  set u : ℂ := 1 - s with hu
  have hure : 1 ≤ u.re := by simp [hu]; linarith
  have hun : ∀ n : ℕ, u ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hu1 : u ≠ 1 := by
    intro h; apply h0; linear_combination -h
  have hs : s = 1 - u := by simp [hu]
  rw [hs, riemannZeta_one_sub hun hu1]
  have h2pi : (2 * (π : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hcos : cos (π * u / 2) ≠ 0 := by
    intro hc
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hk' : u = 2 * k + 1 := by
      field_simp at hk
      linear_combination hk
    have hre' := congrArg Complex.re hk'
    simp at hre'
    -- u = 2k+1 com Re u ≥ 1 ⇒ k ≥ 0 ⇒ s = -2k
    have hk0 : (0:ℤ) ≤ k := by
      have : (0:ℝ) ≤ k := by linarith
      exact_mod_cast this
    rcases (show k = 0 ∨ 0 < k by omega) with h | h
    · apply hu1; rw [hk', h]; simp
    · apply htriv
      refine ⟨(k - 1).toNat, ?_⟩
      have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      have hc : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by exact_mod_cast this
      rw [hc, hs, hk']; ring
  have hz := riemannZeta_ne_zero_of_one_le_re hure
  have hpow : (2 * (π : ℂ)) ^ (-u) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; tauto
  have hG := Complex.Gamma_ne_zero hun
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hG) hcos) hz

/-! ## Truncação e cauda -/

/-- Soma parcial de ordem `N`. -/
noncomputable def P (N : ℕ) (s : ℂ) : ℂ := ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s)

/-- Cauda de ordem `N`. -/
noncomputable def T (N : ℕ) (s : ℂ) : ℂ := riemannZeta s - P N s

theorem decomposicao (N : ℕ) (s : ℂ) : riemannZeta s = P N s + T N s := by
  simp [T]

/-- Num zero da truncação, a cauda carrega todo o valor de `ζ`. -/
theorem cauda_no_zero {N : ℕ} {s : ℂ} (h : P N s = 0) : T N s = riemannZeta s := by
  simp [T, h]

/-- Um zero de `P_N` com `Re s ≥ 1` nunca é zero de `ζ`: a cauda é não nula. -/
theorem zero_truncado_re_ge_one {N : ℕ} {s : ℂ} (h : P N s = 0) (hre : 1 ≤ s.re) :
    T N s ≠ 0 := by
  rw [cauda_no_zero h]; exact riemannZeta_ne_zero_of_one_le_re hre

/-- Um zero de `P_N` com `Re s ≤ 0`, não trivial e `≠ 0`, nunca é zero de `ζ`. -/
theorem zero_truncado_re_nonpos {N : ℕ} {s : ℂ} (h : P N s = 0) (hre : s.re ≤ 0)
    (h0 : s ≠ 0) (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : T N s ≠ 0 := by
  rw [cauda_no_zero h]; exact zeta_ne_zero_re_nonpos hre h0 htriv

/-! ## `P₂`: os zeros ficam no eixo imaginário -/

/-- `k`-ésimo zero de `P₂(s) = 1 + 2^{-s}`. -/
noncomputable def zeroP2 (k : ℤ) : ℂ := (((2 * k + 1) * π / Real.log 2 : ℝ) : ℂ) * I

theorem re_zeroP2 (k : ℤ) : (zeroP2 k).re = 0 := by
  rw [zeroP2, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring

theorem zeroP2_ne_zero (k : ℤ) : zeroP2 k ≠ 0 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hk : (2 * (k : ℝ) + 1) ≠ 0 := by
    intro h
    have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  exact mul_ne_zero (ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero hk Real.pi_ne_zero) hl))
    I_ne_zero

theorem P2_zeroP2 (k : ℤ) : P 2 (zeroP2 k) = 0 := by
  have hl : (Real.log 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos one_lt_two).ne'
  have hlog : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num)]
  simp only [P, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_add]
  rw [one_cpow, show (1:ℂ) + 1 = 2 by norm_num, cpow_def_of_ne_zero two_ne_zero, hlog]
  have : (Real.log 2 : ℂ) * -zeroP2 k = -((2 * k + 1) * π * I) := by
    simp only [zeroP2]; push_cast; field_simp
  rw [this, Complex.exp_neg]
  have he : Complex.exp ((2 * k + 1) * π * I) = -1 := by
    have : (2 * (k:ℂ) + 1) * π * I = π * I + (k : ℂ) * (2 * π * I) := by ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  rw [he]; norm_num

theorem zeta_zeroP2_ne (k : ℤ) : riemannZeta (zeroP2 k) ≠ 0 := by
  refine zeta_ne_zero_re_nonpos (re_zeroP2 k).le (zeroP2_ne_zero k) ?_
  rintro ⟨n, hn⟩
  have := congrArg Complex.re hn
  rw [re_zeroP2] at this; simp at this
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Os zeros de `P₂` estão no eixo imaginário, e a cauda neles é `ζ ≠ 0`. -/
theorem cauda_zeroP2 (k : ℤ) :
    P 2 (zeroP2 k) = 0 ∧ (zeroP2 k).re = 0 ∧ T 2 (zeroP2 k) = riemannZeta (zeroP2 k) ∧
      T 2 (zeroP2 k) ≠ 0 :=
  ⟨P2_zeroP2 k, re_zeroP2 k, cauda_no_zero (P2_zeroP2 k), by
    rw [cauda_no_zero (P2_zeroP2 k)]; exact zeta_zeroP2_ne k⟩

/-! ## A hipótese "existe zero fora da linha" -/

/-- Zero não trivial fora da linha crítica, já localizado na faixa. -/
def ZeroForaDaLinha : Prop :=
  ∃ s : ℂ, riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ s.re ≠ 1 / 2

theorem naoRH_iff : ¬ RiemannHypothesis ↔ ZeroForaDaLinha := by
  constructor
  · intro h
    simp only [RiemannHypothesis, not_forall] at h
    obtain ⟨s, hz, htriv, h1, hre⟩ := h
    refine ⟨s, hz, ?_, ?_, hre⟩
    · by_contra hle; push Not at hle
      have h0 : s ≠ 0 := by
        rintro rfl; rw [riemannZeta_zero] at hz; norm_num at hz
      exact zeta_ne_zero_re_nonpos hle h0 htriv hz
    · by_contra hle; push Not at hle
      exact riemannZeta_ne_zero_of_one_le_re hle hz
  · rintro ⟨s, hz, h0, h1, hre⟩ hRH
    apply hre
    refine hRH s hz ?_ ?_
    · rintro ⟨n, rfl⟩
      simp at h0
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · rintro rfl; simp at h1

end ATK.ZerosTruncados

#print axioms ATK.ZerosTruncados.zeta_ne_zero_re_nonpos
#print axioms ATK.ZerosTruncados.zero_truncado_re_ge_one
#print axioms ATK.ZerosTruncados.zero_truncado_re_nonpos
#print axioms ATK.ZerosTruncados.cauda_zeroP2
#print axioms ATK.ZerosTruncados.naoRH_iff

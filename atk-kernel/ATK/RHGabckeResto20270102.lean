import ATK.RHEFA20270102
import ATK.RHChiRS20270101

-- Serve a: rh (cota de Gabcke, tijolo 5a). Z(t) = 2Re(ω·S_N) + ω·R_N exato; Gabcke ⟺ cota do resto de Hankel.

/-! # A cota de Gabcke reduzida ao resto de Hankel

Na reta crítica `s = ½ + it`, com a equação funcional aproximada (#544) e `ω(t)χ(s) = conj ω(t)` (#537):
`Z(t) = 2·Re(ω(t)·Σ_{n≤N} n^{−s}) + ω(t)·R_N(t)` exatamente, onde
`R_N(t) = Γ(1−s)e^{−iπs}/(2πi)·H_N δ s` (qualquer `2πN < δ < 2π(N+1)`).
Logo a cota de Gabcke (forma da rodada 551 da outra frente) equivale a uma cota só sobre o resto de Hankel.
-/

namespace ATK.RHGabckeResto
open Complex Set Filter Topology ComplexConjugate
open ATK.RHFaseRS (omega)
open ATK.RHChiRS (chi)
open ATK.RHZetaResto (HN S)
open ATK.RHEFA (χ T)

/-- `χ` da equação funcional aproximada = `Γℝ(1−s)/Γℝ(s)` (#537). -/
theorem chi_eq_χ {s : ℂ} (hs : ∀ n : ℕ, 1 - s ≠ -(2 * n + 1)) : chi s = χ s := by
  have h := Complex.Gammaℝ_div_Gammaℝ_one_sub hs
  rw [sub_sub_cancel] at h
  rw [chi, h, Complex.Gammaℂ_def, χ]
  have hsin : Complex.cos (Real.pi * (1 - s) / 2) = Complex.sin (Real.pi * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 by ring, Complex.cos_pi_div_two_sub]
  rw [hsin, show -(1 - s) = s - 1 by ring]
  push_cast; ring

theorem reta_ok (t : ℝ) : ∀ n : ℕ, (1 : ℂ) - (1 / 2 + t * I) ≠ -(2 * n + 1) := by
  intro n h
  have := congrArg Complex.re h; simp at this; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]

theorem reta_ne_one (t : ℝ) : (1 / 2 + t * I : ℂ) ≠ 1 := by
  intro h; have := congrArg Complex.re h; simp at this

theorem gamma_reta_ne_zero (t : ℝ) : Gamma (1 - (1 / 2 + t * I)) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro m hm
  have := congrArg Complex.re hm; simp at this; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]

/-- `T_N(½+it) = conj(S_N(½+it))`. -/
theorem T_conj_S (N : ℕ) (t : ℝ) : T N (1 / 2 + t * I) = conj (S N (1 / 2 + t * I)) := by
  unfold ATK.RHEFA.T ATK.RHZetaResto.S
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  set x : ℂ := ((j + 1 : ℕ) : ℂ)
  have harg : x.arg ≠ Real.pi := by
    rw [show x = (((j + 1 : ℕ) : ℝ) : ℂ) by simp [x], Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  have hcx : conj x = x := by simp [x]
  have hc : conj (x ^ (1 / 2 + t * I)) = x ^ (conj (1 / 2 + (t : ℂ) * I)) := by
    rw [Complex.cpow_conj _ _ harg, hcx]
  have hconj : conj (1 / 2 + (t : ℂ) * I) = -(1 / 2 + t * I - 1) := by
    apply Complex.ext <;> simp; norm_num
  rw [map_div₀, map_one, hc, hconj, Complex.cpow_neg, div_inv_eq_mul, one_mul]


/-- Resto de Hankel na reta crítica. -/
noncomputable def Rem (N : ℕ) (δ t : ℝ) : ℂ :=
  Gamma (1 - (1 / 2 + t * I)) * cexp (-(Real.pi * I * (1 / 2 + t * I))) / (2 * Real.pi * I) * HN N δ (1 / 2 + t * I)

/-- **Z(t) exato**: `Z(t) = 2·Re(ω·S_N) + ω·R_N`, para `2πN < δ < 2π(N+1)`. -/
theorem hardyZ_efa (N : ℕ) {δ : ℝ} (h1 : 2 * Real.pi * N < δ) (h2 : δ < ATK.RHRemovivel.ρM N) (t : ℝ) :
    (hardyZ t : ℂ) = 2 * ((omega t * S N (1 / 2 + t * I)).re : ℂ) + omega t * Rem N δ t := by
  rw [ATK.RHFaseRS.hardyZ_eq_omega_mul_zeta,
    ATK.RHEFA.efa N N h1 h2 (reta_ne_one t) (gamma_reta_ne_zero t), ← chi_eq_χ (reta_ok t), T_conj_S, Rem]
  have hc := ATK.RHChiRS.omega_mul_chi_conj t
  have hre : (2 * ((omega t * S N (1 / 2 + t * I)).re : ℂ)) =
      omega t * S N (1 / 2 + t * I) + conj (omega t * S N (1 / 2 + t * I)) := by
    rw [Complex.add_conj]; push_cast; ring
  rw [hre, map_mul, ← hc]
  ring

/-! ## A forma da cota de Gabcke (definições copiadas da rodada 551 da outra frente, `RHRSBridge551`) -/

noncomputable def rsA (t : ℝ) := Real.sqrt (t / (2 * Real.pi))
noncomputable def rsN (t : ℝ) := ⌊rsA t⌋₊
noncomputable def rsZ (t : ℝ) := 1 - 2 * (rsA t - rsN t)
noncomputable def rsSum (t : ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, Complex.exp (((-t * Real.log (k + 1) : ℝ) : ℂ) * I) / (Real.sqrt (k + 1) : ℂ)
noncomputable def rsCorr (t : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * Real.cos ((Real.pi / 2) * (rsZ t ^ 2 + 3 / 4)) /
    (Real.cos (Real.pi * rsZ t) * Real.sqrt (rsA t))
noncomputable def rsError (t : ℝ) := (127 / 1000 : ℝ) / (Real.sqrt t * Real.sqrt (Real.sqrt t))
noncomputable def rsMain (t : ℝ) : ℝ :=
  2 * (rsSum t (rsN t) * (Gammaℝ (1 / 2 + (t : ℂ) * I) / (‖Gammaℝ (1 / 2 + (t : ℂ) * I)‖ : ℂ))).re +
    rsCorr t (rsN t)
def GabckeBound : Prop :=
  ∀ t : ℝ, 200 ≤ t → Real.cos (Real.pi * rsZ t) ≠ 0 → |hardyZ t - rsMain t| ≤ rsError t

theorem rsSum_eq_S (t : ℝ) (n : ℕ) : rsSum t n = S n (1 / 2 + t * I) := by
  unfold rsSum ATK.RHZetaResto.S
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := ATK.RHFaseRS.termo_rs (k + 1) (Nat.succ_pos k) t
  push_cast at h ⊢
  rw [← h, Complex.cpow_neg, inv_eq_one_div]

/-- Raio padrão `δ = 2π(N + ½)`. -/
noncomputable def δr (N : ℕ) : ℝ := 2 * Real.pi * (N + 1 / 2)

theorem δr_ok (N : ℕ) : 2 * Real.pi * N < δr N ∧ δr N < ATK.RHRemovivel.ρM N := by
  unfold δr ATK.RHRemovivel.ρM; constructor <;> nlinarith [Real.pi_pos]

/-- Cota do resto de Hankel na forma de Gabcke. -/
def RestoBound : Prop :=
  ∀ t : ℝ, 200 ≤ t → Real.cos (Real.pi * rsZ t) ≠ 0 →
    |(omega t * Rem (rsN t) (δr (rsN t)) t).re - rsCorr t (rsN t)| ≤ rsError t

/-- **Redução exata**: a cota de Gabcke equivale à cota do resto de Hankel. -/
theorem gabcke_iff_resto : GabckeBound ↔ RestoBound := by
  have key : ∀ t : ℝ, hardyZ t - rsMain t =
      (omega t * Rem (rsN t) (δr (rsN t)) t).re - rsCorr t (rsN t) := by
    intro t
    have h := hardyZ_efa (rsN t) (δr_ok (rsN t)).1 (δr_ok (rsN t)).2 t
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re] at hre
    rw [rsMain, rsSum_eq_S, show (Gammaℝ (1 / 2 + (t : ℂ) * I) / (‖Gammaℝ (1 / 2 + (t : ℂ) * I)‖ : ℂ)) = omega t
      from rfl, mul_comm (S _ _) (omega t)]
    have h2 : ((2 : ℂ) * ((omega t * S (rsN t) (1 / 2 + t * I)).re : ℂ)).re =
        2 * (omega t * S (rsN t) (1 / 2 + t * I)).re := by simp
    have h3 : ((2 : ℂ) * ((omega t * S (rsN t) (1 / 2 + t * I)).re : ℂ)).re =
        (2 : ℂ).re * (((omega t * S (rsN t) (1 / 2 + t * I)).re : ℂ)).re -
          (2 : ℂ).im * (((omega t * S (rsN t) (1 / 2 + t * I)).re : ℂ)).im := by
      rw [Complex.mul_re]
    have hre' : hardyZ t = 2 * (omega t * S (rsN t) (1 / 2 + t * I)).re +
        (omega t * Rem (rsN t) (δr (rsN t)) t).re := by
      have := congrArg Complex.re h
      rw [Complex.ofReal_re, Complex.add_re, h2] at this
      exact this
    rw [hre']; ring
  constructor
  · intro hG t ht hc; rw [← key]; exact hG t ht hc
  · intro hR t ht hc; rw [key]; exact hR t ht hc

end ATK.RHGabckeResto

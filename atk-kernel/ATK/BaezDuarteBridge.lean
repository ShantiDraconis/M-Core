import ATK.MellinRho
import ATK.RiemannStates
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# ATK — Ponte B1 provada: `D_N → 0 ⇒ Hipótese de Riemann` (Nyman–Beurling–Báez-Duarte)

Este arquivo **descarrega a ponte B1** (`ATK.Conditional.Riemann.BaezDuarteCriterion`), que até
aqui era hipótese ("publicada, não formalizada"). Prova-se no kernel, sem hipóteses:

  `baezDuarteCriterion : Tendsto DN atTop (𝓝 0) → RiemannHypothesis`

com `RiemannHypothesis` **da Mathlib** e `D_N` a família concreta `ρ_k(t) = {1/(k t)}`.

Argumento (direção "fácil" de Nyman–Beurling, versão de Báez-Duarte):

1. Se `ζ(s) = 0` com `1/2 < Re s < 1`, então `∫_0^∞ ρ_k(t) t^{s−1} dt = 0` para todo `k ≥ 1`
   (`ATK.MellinRho.mellin_rho_eq_zero`), enquanto `∫_0^∞ χ(t) t^{s−1} dt = 1/s`.
2. Logo, para qualquer resíduo `f = χ − Σ c_k ρ_{k+1}`: `∫_0^∞ f(t) t^{s−1} dt = 1/s`.
3. Mas `|∫ f t^{s−1}| ≤ (λ‖f‖² + 1/(λ(2σ−1)))/2 + ‖f‖/(1−σ)` (Cauchy–Schwarz elementar em
   `(0,1]`; em `(1,∞)`, `f = −S/t` e `S² ≤ ‖f‖²`). Com `D_N → 0` o lado direito fica `< 1/|s|`:
   contradição. Portanto `ζ ≠ 0` em `1/2 < Re s < 1`.
4. `ζ ≠ 0` em `Re s ≥ 1` (Mathlib) e a equação funcional (Mathlib) cobrem `Re s < 1/2`.

Depois deste arquivo, a rota de Riemann depende **apenas** da obrigação O1 (`D_N → 0`,
equivalentemente `inf_N D_N = 0`), que continua aberta.
-/

open Complex Set MeasureTheory Filter Topology

namespace ATK.BaezDuarteBridge

open ATK.Conditional.Riemann ATK.RiemannConcrete ATK.RiemannFaithful ATK.MellinRho ATK.ZetaStrip

/-! ## Transformada de Mellin de `χ` -/

theorem chi_complex (t : ℝ) :
    ((chi t : ℝ) : ℂ) = Set.indicator (Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ)) t := by
  unfold chi
  by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht]

theorem hasMellin_chi {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t => ((chi t : ℝ) : ℂ)) s (1 / s) := by
  have hfun : (fun t => ((chi t : ℝ) : ℂ)) = Set.indicator (Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ)) :=
    funext chi_complex
  rw [hfun]
  exact hasMellin_one_Ioc hs

/-! ## O resíduo -/

/-- O resíduo real `χ − Σ_k c_k ρ_{k+1}`. -/
noncomputable def res {N : ℕ} (c : Fin N → ℝ) (t : ℝ) : ℝ :=
  chi t - ∑ k : Fin N, c k * rho (k.val + 1) t

/-- A constante da cauda: `S = Σ_k c_k/(k+1)`. -/
noncomputable def tailS {N : ℕ} (c : Fin N → ℝ) : ℝ := ∑ k : Fin N, c k / ((k.val : ℝ) + 1)

theorem residualSq_eq_res {N : ℕ} (c : Fin N → ℝ) :
    residualSq N c = ∫ t in Ioi (0 : ℝ), res c t ^ 2 := rfl

theorem integrable_res_sq {N : ℕ} (c : Fin N → ℝ) :
    IntegrableOn (fun t => res c t ^ 2) (Ioi 0) := integrable_residual N c

/-- **Passo 2**: se `ζ(s) = 0` com `0 < Re s < 1`, então `∫_0^∞ res(t) t^{s−1} dt = 1/s`. -/
theorem mellin_res {N : ℕ} (c : Fin N → ℝ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hz : riemannZeta s = 0) :
    MellinConvergent (fun t => ((res c t : ℝ) : ℂ)) s ∧
      mellin (fun t => ((res c t : ℝ) : ℂ)) s = 1 / s := by
  have hχ := hasMellin_chi hs0
  have hρ : ∀ k : Fin N, MellinConvergent (fun t => ((rho (k.val + 1) t : ℝ) : ℂ)) s :=
    fun k => mellinConvergent_rho (Nat.succ_pos _) hs0 hs1
  have hρ0 : ∀ k : Fin N,
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • ((rho (k.val + 1) t : ℝ) : ℂ) = 0 :=
    fun k => mellin_rho_eq_zero (Nat.succ_pos _) hs0 hs1 hz
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • ((res c t : ℝ) : ℂ) =
      (t : ℂ) ^ (s - 1) • ((chi t : ℝ) : ℂ) -
        ∑ k : Fin N, (c k : ℂ) * ((t : ℂ) ^ (s - 1) • ((rho (k.val + 1) t : ℝ) : ℂ)) := by
    intro t
    simp only [res, smul_eq_mul]
    push_cast
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hint : ∀ k : Fin N, Integrable
      (fun t : ℝ => (c k : ℂ) * ((t : ℂ) ^ (s - 1) • ((rho (k.val + 1) t : ℝ) : ℂ)))
      (volume.restrict (Ioi 0)) :=
    fun k => Integrable.const_mul (hρ k) _
  have hsum : Integrable
      (fun t : ℝ => ∑ k : Fin N, (c k : ℂ) * ((t : ℂ) ^ (s - 1) • ((rho (k.val + 1) t : ℝ) : ℂ)))
      (volume.restrict (Ioi 0)) :=
    integrable_finsetSum _ fun k _ => hint k
  have hdiff : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((chi t : ℝ) : ℂ) -
      ∑ k : Fin N, (c k : ℂ) * ((t : ℂ) ^ (s - 1) • ((rho (k.val + 1) t : ℝ) : ℂ))) (Ioi 0) :=
    Integrable.sub hχ.1 hsum
  refine ⟨hdiff.congr_fun (fun t _ => (hpt t).symm) measurableSet_Ioi, ?_⟩
  have hχ2 : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • ((chi t : ℝ) : ℂ) = 1 / s := hχ.2
  unfold mellin
  simp_rw [hpt]
  rw [integral_sub hχ.1 hsum, integral_finsetSum _ (fun k _ => hint k), hχ2]
  simp_rw [integral_const_mul, hρ0, mul_zero, Finset.sum_const_zero, sub_zero]

/-- `‖∫_0^∞ f(t) t^{s−1} dt‖ ≤ ∫_0^∞ t^{σ−1} |f(t)| dt`. -/
theorem norm_mellin_le (f : ℝ → ℝ) (s : ℂ) :
    ‖mellin (fun t => ((f t : ℝ) : ℂ)) s‖ ≤ ∫ t in Ioi (0 : ℝ), t ^ (s.re - 1) * |f t| := by
  unfold mellin
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, Complex.norm_real,
    Real.norm_eq_abs]

/-! ## A cauda `(1, ∞)` -/

theorem rho_of_gt_one {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 1 < t) : rho k t = 1 / ((k : ℝ) * t) := by
  unfold rho
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < (k : ℝ) * t := mul_pos (by linarith) (by linarith)
  rw [Int.fract_eq_self]
  constructor
  · exact le_of_lt (one_div_pos.mpr hpos)
  · rw [div_lt_one hpos]; nlinarith

theorem res_of_gt_one {N : ℕ} (c : Fin N → ℝ) {t : ℝ} (ht : 1 < t) :
    res c t = -tailS c / t := by
  have ht0 : (0 : ℝ) < t := by linarith
  unfold res tailS
  rw [chi_of_gt_one ht, zero_sub]
  have hk : ∀ k : Fin N, c k * rho (k.val + 1) t = c k / ((k.val : ℝ) + 1) / t := by
    intro k
    rw [rho_of_gt_one (Nat.succ_pos _) ht]
    have hk1 : ((k.val : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.sum_div, neg_div]

/-- `∫_1^∞ res² = S²`. -/
theorem integral_tail_sq {N : ℕ} (c : Fin N → ℝ) :
    ∫ t in Ioi (1 : ℝ), res c t ^ 2 = tailS c ^ 2 := by
  have hpt : ∀ t ∈ Ioi (1 : ℝ), res c t ^ 2 = tailS c ^ 2 * t ^ (-2 : ℝ) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [res_of_gt_one c ht, Real.rpow_neg ht0.le, Real.rpow_two]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

/-- `S² ≤ ‖res‖²`. -/
theorem tailS_sq_le {N : ℕ} (c : Fin N → ℝ) : tailS c ^ 2 ≤ residualSq N c := by
  rw [← integral_tail_sq, residualSq_eq_res]
  exact setIntegral_mono_set (integrable_res_sq c)
    (Eventually.of_forall fun t => sq_nonneg _) (Ioi_subset_Ioi zero_le_one).eventuallyLE

/-- `∫_1^∞ t^{σ−1} |res| = |S|/(1−σ)` para `σ < 1`. -/
theorem integral_tail_weighted {N : ℕ} (c : Fin N → ℝ) {σ : ℝ} (hσ : σ < 1) :
    ∫ t in Ioi (1 : ℝ), t ^ (σ - 1) * |res c t| = |tailS c| / (1 - σ) := by
  have hpt : ∀ t ∈ Ioi (1 : ℝ), t ^ (σ - 1) * |res c t| = |tailS c| * t ^ (σ - 2) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have e : t ^ (σ - 2) = t ^ (σ - 1) / t := by
      rw [show σ - 2 = (σ - 1) - 1 by ring]
      exact Real.rpow_sub_one ht0.ne' _
    rw [res_of_gt_one c ht, abs_div, abs_neg, abs_of_pos ht0, e]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
  have h1 : σ - 2 + 1 ≠ 0 := by intro h; linarith
  have h2 : 1 - σ ≠ 0 := by intro h; linarith
  field_simp
  ring

/-! ## A parte `(0, 1]` -/

theorem amgm {a b l : ℝ} (hl : 0 < l) : b * a ≤ (l * a ^ 2 + b ^ 2 / l) / 2 := by
  have h2 : 0 ≤ (l * a - b) ^ 2 / l := div_nonneg (sq_nonneg _) hl.le
  have h3 : (l * a - b) ^ 2 / l = l * a ^ 2 - 2 * a * b + b ^ 2 / l := by
    field_simp
    ring
  nlinarith [h2, h3]

theorem integral_rpow_Ioc {r : ℝ} (hr : -1 < r) : ∫ t in Ioc (0 : ℝ) 1, t ^ r = 1 / (r + 1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hr), Real.one_rpow,
    Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

theorem integrableOn_rpow_Ioc {r : ℝ} (hr : -1 < r) : IntegrableOn (fun t : ℝ => t ^ r) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' hr)

/-- Em `(0,1]`: `∫ t^{σ−1}|res| ≤ (λ‖res‖² + 1/(λ(2σ−1)))/2`. -/
theorem integral_head_le {N : ℕ} (c : Fin N → ℝ) {σ : ℝ} (hσ : 1 / 2 < σ) {l : ℝ} (hl : 0 < l)
    (hint : IntegrableOn (fun t => t ^ (σ - 1) * |res c t|) (Ioc 0 1)) :
    ∫ t in Ioc (0 : ℝ) 1, t ^ (σ - 1) * |res c t| ≤
      (l * residualSq N c + 1 / (l * (2 * σ - 1))) / 2 := by
  have hr2 : IntegrableOn (fun t => res c t ^ 2) (Ioc 0 1) :=
    (integrable_res_sq c).mono_set Ioc_subset_Ioi_self
  have hpow : IntegrableOn (fun t : ℝ => t ^ (2 * σ - 2)) (Ioc 0 1) :=
    integrableOn_rpow_Ioc (by linarith)
  have hg : IntegrableOn (fun t => (l * res c t ^ 2 + t ^ (2 * σ - 2) / l) / 2) (Ioc 0 1) :=
    Integrable.div_const (Integrable.add (Integrable.const_mul hr2 l) (Integrable.div_const hpow l)) 2
  have hle : ∫ t in Ioc (0 : ℝ) 1, t ^ (σ - 1) * |res c t| ≤
      ∫ t in Ioc (0 : ℝ) 1, (l * res c t ^ 2 + t ^ (2 * σ - 2) / l) / 2 := by
    refine setIntegral_mono_on hint hg measurableSet_Ioc fun t ht => ?_
    have hsq : t ^ (2 * σ - 2) = (t ^ (σ - 1)) ^ 2 := by
      rw [show 2 * σ - 2 = (σ - 1) * 2 by ring, Real.rpow_mul ht.1.le, Real.rpow_two]
    rw [hsq, ← sq_abs (res c t)]
    exact amgm hl
  have hval : ∫ t in Ioc (0 : ℝ) 1, (l * res c t ^ 2 + t ^ (2 * σ - 2) / l) / 2 =
      (l * ∫ t in Ioc (0 : ℝ) 1, res c t ^ 2) / 2 + (1 / (2 * σ - 1)) / l / 2 := by
    rw [integral_div, integral_add (Integrable.const_mul hr2 l) (Integrable.div_const hpow l),
      integral_const_mul, integral_div, integral_rpow_Ioc (by linarith)]
    ring_nf
  have hR : ∫ t in Ioc (0 : ℝ) 1, res c t ^ 2 ≤ residualSq N c := by
    rw [residualSq_eq_res]
    exact setIntegral_mono_set (integrable_res_sq c)
      (Eventually.of_forall fun t => sq_nonneg _) Ioc_subset_Ioi_self.eventuallyLE
  have h2σ : 0 < 2 * σ - 1 := by linarith
  calc ∫ t in Ioc (0 : ℝ) 1, t ^ (σ - 1) * |res c t| ≤ _ := hle
    _ = (l * ∫ t in Ioc (0 : ℝ) 1, res c t ^ 2) / 2 + (1 / (2 * σ - 1)) / l / 2 := hval
    _ ≤ (l * residualSq N c) / 2 + (1 / (2 * σ - 1)) / l / 2 := by
        have := mul_le_mul_of_nonneg_left hR hl.le
        linarith
    _ = (l * residualSq N c + 1 / (l * (2 * σ - 1))) / 2 := by
        field_simp

theorem integral_head_energy_le {N : ℕ} (c : Fin N → ℝ) {σ : ℝ} (hσ : 1 / 2 < σ) {l : ℝ} (hl : 0 < l)
    (hint : IntegrableOn (fun t => t ^ (σ - 1) * |res c t|) (Ioc 0 1)) :
    ∫ t in Ioc (0 : ℝ) 1, t ^ (σ - 1) * |res c t| ≤
      (l * (∫ t in Ioc (0 : ℝ) 1, res c t ^ 2) + 1 / (l * (2 * σ - 1))) / 2 := by
  have hr2 : IntegrableOn (fun t => res c t ^ 2) (Ioc 0 1) :=
    (integrable_res_sq c).mono_set Ioc_subset_Ioi_self
  have hpow : IntegrableOn (fun t : ℝ => t ^ (2 * σ - 2)) (Ioc 0 1) :=
    integrableOn_rpow_Ioc (by linarith)
  have hg : IntegrableOn (fun t => (l * res c t ^ 2 + t ^ (2 * σ - 2) / l) / 2) (Ioc 0 1) :=
    Integrable.div_const (Integrable.add (Integrable.const_mul hr2 l) (Integrable.div_const hpow l)) 2
  have hle : ∫ t in Ioc (0 : ℝ) 1, t ^ (σ - 1) * |res c t| ≤
      ∫ t in Ioc (0 : ℝ) 1, (l * res c t ^ 2 + t ^ (2 * σ - 2) / l) / 2 := by
    refine setIntegral_mono_on hint hg measurableSet_Ioc fun t ht => ?_
    have hsq : t ^ (2 * σ - 2) = (t ^ (σ - 1)) ^ 2 := by
      rw [show 2 * σ - 2 = (σ - 1) * 2 by ring, Real.rpow_mul ht.1.le, Real.rpow_two]
    rw [hsq, ← sq_abs (res c t)]
    exact amgm hl
  have hval : ∫ t in Ioc (0 : ℝ) 1, (l * res c t ^ 2 + t ^ (2 * σ - 2) / l) / 2 =
      (l * ∫ t in Ioc (0 : ℝ) 1, res c t ^ 2) / 2 + (1 / (2 * σ - 1)) / l / 2 := by
    rw [integral_div, integral_add (Integrable.const_mul hr2 l) (Integrable.div_const hpow l),
      integral_const_mul, integral_div, integral_rpow_Ioc (by linarith)]
    ring_nf
  calc ∫ t in Ioc (0 : ℝ) 1, t ^ (σ - 1) * |res c t| ≤ _ := hle
    _ = (l * ∫ t in Ioc (0 : ℝ) 1, res c t ^ 2) / 2 + (1 / (2 * σ - 1)) / l / 2 := hval
    _ = (l * (∫ t in Ioc (0 : ℝ) 1, res c t ^ 2) + 1 / (l * (2 * σ - 1))) / 2 := by
      have h2σ : 0 < 2 * σ - 1 := by linarith
      field_simp


/-- Exact partition of energy: the reciprocal tail is not counted twice. -/
theorem residualSq_head_tail_exact {N : ℕ} (c : Fin N → ℝ) :
    residualSq N c = (∫ t in Ioc (0 : ℝ) 1, res c t ^ 2) + tailS c ^ 2 := by
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => absurd hx2 (not_lt.mpr hx1.2)
  have hr := integrable_res_sq c
  have hsplit := setIntegral_union hdisj measurableSet_Ioi
    (hr.mono_set Ioc_subset_Ioi_self) (hr.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hsplit
  rw [residualSq_eq_res, hsplit, integral_tail_sq]

/-- Improved Mellin estimate: separate head and tail energies before
    adding the two Young inequalities, rather than bounding each by total energy. -/
theorem key_ineq_energy_partition {N : ℕ} (c : Fin N → ℝ) {s : ℂ}
    (hs0 : 1 / 2 < s.re) (hs1 : s.re < 1) (hz : riemannZeta s = 0)
    {l : ℝ} (hl : 0 < l) :
    1 / ‖s‖ ≤ (l * residualSq N c +
      (1 / (2 * s.re - 1) + (1 / (1 - s.re)) ^ 2) / l) / 2 := by
  obtain ⟨hconv,hval⟩ := mellin_res c (by linarith) hs1 hz
  have hnorm := norm_mellin_le (res c) s
  rw [hval,norm_div,norm_one] at hnorm
  have hw : IntegrableOn (fun t => t ^ (s.re - 1) * |res c t|) (Ioi 0) := by
    refine IntegrableOn.congr_fun (Integrable.norm hconv) (fun t ht => ?_) measurableSet_Ioi
    simp only
    rw [norm_smul,norm_cpow_eq_rpow_re_of_pos ht,sub_re,one_re,Complex.norm_real,Real.norm_eq_abs]
  have hsplit : ∫ t in Ioi (0 : ℝ), t ^ (s.re - 1) * |res c t| =
      (∫ t in Ioc (0 : ℝ) 1, t ^ (s.re - 1) * |res c t|) +
        ∫ t in Ioi (1 : ℝ), t ^ (s.re - 1) * |res c t| := by
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => absurd hx2 (not_lt.mpr hx1.2)
    have hu := setIntegral_union hdisj measurableSet_Ioi (hw.mono_set Ioc_subset_Ioi_self)
      (hw.mono_set (Ioi_subset_Ioi zero_le_one))
    rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hu
    exact hu
  have hh := integral_head_energy_le c hs0 hl (hw.mono_set Ioc_subset_Ioi_self)
  have ht := integral_tail_weighted c hs1
  have ha := amgm (a := |tailS c|) (b := 1/(1-s.re)) hl
  rw [sq_abs] at ha
  have he := residualSq_head_tail_exact c
  rw [hsplit, ht] at hnorm
  have hdiv : |tailS c| / (1-s.re) = (1/(1-s.re))*|tailS c| := by ring
  rw [hdiv] at hnorm
  have hlin : 1/(l*(2*s.re-1)) = (1/(2*s.re-1))/l := by
    have hs : 2*s.re-1 ≠ 0 := by linarith
    field_simp
  rw [hlin] at hh
  calc 1 / ‖s‖ ≤ (∫ t in Ioc (0 : ℝ) 1, t ^ (s.re-1) * |res c t|) +
      (1/(1-s.re))*|tailS c| := hnorm
    _ ≤ _ := add_le_add hh ha
    _ = _ := by rw [he,add_div]; ring

#print axioms integral_head_energy_le
#print axioms residualSq_head_tail_exact
#print axioms key_ineq_energy_partition

/-! ## A desigualdade-chave e a não anulação na faixa -/

/-- **Desigualdade-chave**: se `ζ(s) = 0`, `1/2 < σ < 1`, então para todo resíduo e todo `λ > 0`,
`1/|s| ≤ (λ‖res‖² + 1/(λ(2σ−1)))/2 + √‖res‖²/(1−σ)`. -/
theorem key_ineq {N : ℕ} (c : Fin N → ℝ) {s : ℂ} (hs0 : 1 / 2 < s.re) (hs1 : s.re < 1)
    (hz : riemannZeta s = 0) {l : ℝ} (hl : 0 < l) :
    1 / ‖s‖ ≤ (l * residualSq N c + 1 / (l * (2 * s.re - 1))) / 2 +
      Real.sqrt (residualSq N c) / (1 - s.re) := by
  obtain ⟨hconv, hval⟩ := mellin_res c (by linarith) hs1 hz
  have hnorm := norm_mellin_le (res c) s
  rw [hval, norm_div, norm_one] at hnorm
  -- integrabilidade do peso
  have hw : IntegrableOn (fun t => t ^ (s.re - 1) * |res c t|) (Ioi 0) := by
    refine IntegrableOn.congr_fun (Integrable.norm hconv) (fun t ht => ?_) measurableSet_Ioi
    simp only
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, Complex.norm_real,
      Real.norm_eq_abs]
  have hsplit : ∫ t in Ioi (0 : ℝ), t ^ (s.re - 1) * |res c t| =
      (∫ t in Ioc (0 : ℝ) 1, t ^ (s.re - 1) * |res c t|) +
        ∫ t in Ioi (1 : ℝ), t ^ (s.re - 1) * |res c t| := by
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => absurd hx2 (not_lt.mpr hx1.2)
    have hu := setIntegral_union hdisj measurableSet_Ioi (hw.mono_set Ioc_subset_Ioi_self)
      (hw.mono_set (Ioi_subset_Ioi zero_le_one))
    rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hu
    exact hu
  have hhead := integral_head_le c hs0 hl (hw.mono_set Ioc_subset_Ioi_self)
  have htail := integral_tail_weighted c hs1
  have hS : |tailS c| ≤ Real.sqrt (residualSq N c) := Real.abs_le_sqrt (tailS_sq_le c)
  have h1σ : 0 < 1 - s.re := by linarith
  have hS' : |tailS c| / (1 - s.re) ≤ Real.sqrt (residualSq N c) / (1 - s.re) :=
    div_le_div_of_nonneg_right hS h1σ.le
  calc 1 / ‖s‖ ≤ ∫ t in Ioi (0 : ℝ), t ^ (s.re - 1) * |res c t| := hnorm
    _ = (∫ t in Ioc (0 : ℝ) 1, t ^ (s.re - 1) * |res c t|) +
          ∫ t in Ioi (1 : ℝ), t ^ (s.re - 1) * |res c t| := hsplit
    _ ≤ (l * residualSq N c + 1 / (l * (2 * s.re - 1))) / 2 + |tailS c| / (1 - s.re) :=
        add_le_add hhead (le_of_eq htail)
    _ ≤ _ := by gcongr

/-- **`D_N → 0` ⇒ `ζ(s) ≠ 0` na faixa `1/2 < Re s < 1`.** -/
theorem zeta_ne_zero_strip (hD : Tendsto DN atTop (𝓝 0)) {s : ℂ} (hs0 : 1 / 2 < s.re)
    (hs1 : s.re < 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hsne : s ≠ 0 := by intro h; rw [h, zero_re] at hs0; linarith
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hsne
  set σ := s.re with hσ
  set A : ℝ := 1 / ‖s‖ with hA
  have hA0 : 0 < A := one_div_pos.mpr hsn
  have h2σ : 0 < 2 * σ - 1 := by linarith
  have h1σ : 0 < 1 - σ := by linarith
  set l : ℝ := 1 / (A * (2 * σ - 1)) with hl
  have hl0 : 0 < l := one_div_pos.mpr (mul_pos hA0 h2σ)
  have hlA : 1 / (l * (2 * σ - 1)) = A := by
    rw [hl]; field_simp
  set δ : ℝ := A * (1 - σ) / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set ε : ℝ := min (A / (2 * l)) (δ ^ 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := (hD.eventually (gt_mem_nhds hε0)).exists
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt (show (⨅ c : Fin N → ℝ, residualSq N c) < ε from hN)
  have hR0 : 0 ≤ residualSq N c := integral_nonneg fun _ => sq_nonneg _
  have hkey := key_ineq c hs0 hs1 hz hl0
  rw [← hσ, ← hA, hlA] at hkey
  have hc1 : residualSq N c < A / (2 * l) := lt_of_lt_of_le hc (min_le_left _ _)
  have hc2 : residualSq N c < δ ^ 2 := lt_of_lt_of_le hc (min_le_right _ _)
  have hlR : l * residualSq N c < A / 2 := by
    have := mul_lt_mul_of_pos_left hc1 hl0
    have heq : l * (A / (2 * l)) = A / 2 := by field_simp
    linarith
  have hsq : Real.sqrt (residualSq N c) < δ := by
    rw [show δ = Real.sqrt (δ ^ 2) from (Real.sqrt_sq hδ0.le).symm]
    exact Real.sqrt_lt_sqrt hR0 hc2
  have hsqd : Real.sqrt (residualSq N c) / (1 - σ) < A / 4 := by
    rw [div_lt_iff₀ h1σ]
    have : δ = A / 4 * (1 - σ) := by rw [hδ]; ring
    linarith
  linarith

/-! ## Da faixa à Hipótese de Riemann (equação funcional da Mathlib) -/

/-- Se `ζ ≠ 0` em `1/2 < Re s < 1`, vale a Hipótese de Riemann (enunciado da Mathlib). -/
theorem riemannHypothesis_of_strip (h : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  intro s hz htriv _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `Re s < 1/2`: refletir por `w = 1 − s`
    set w : ℂ := 1 - s with hw
    have hwre : 1 / 2 < w.re := by rw [hw, sub_re, one_re]; linarith
    have hw0 : ∀ n : ℕ, w ≠ -n := by
      intro n hn
      have := congrArg Complex.re hn
      rw [neg_re, natCast_re] at this
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hζw : riemannZeta w ≠ 0 := by
      rcases le_or_gt 1 w.re with h1 | h1
      · exact riemannZeta_ne_zero_of_one_le_re h1
      · exact h w hwre h1
    by_cases hw1 : w = 1
    · have hs0 : s = 0 := by linear_combination -hw1 + hw
      rw [hs0, riemannZeta_zero] at hz
      norm_num at hz
    · have hfe := riemannZeta_one_sub hw0 hw1
      rw [show (1 : ℂ) - w = s by rw [hw]; ring, hz] at hfe
      have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2π : (2 : ℂ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero hπ
      have hpow : ((2 : ℂ) * Real.pi) ^ (-w) ≠ 0 := by
        intro hp
        rw [cpow_eq_zero_iff] at hp
        exact h2π hp.1
      have hΓ : Gamma w ≠ 0 := Complex.Gamma_ne_zero hw0
      have hcos : Complex.cos (Real.pi * w / 2) ≠ 0 := by
        intro hc
        obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
        have h2 : w * Real.pi = (2 * k + 1) * Real.pi := by linear_combination 2 * hk
        have hwk : w = 2 * k + 1 := mul_right_cancel₀ hπ h2
        have hre : w.re = 2 * (k : ℝ) + 1 := by
          rw [hwk]; simp
        have hk0 : (0 : ℤ) ≤ k := by
          by_contra hneg
          have : k ≤ -1 := by omega
          have : (k : ℝ) ≤ -1 := by exact_mod_cast this
          linarith
        have hk1 : k ≠ 0 := by
          intro hk0'
          apply hw1
          rw [hwk, hk0']
          simp
        apply htriv
        refine ⟨(k - 1).toNat, ?_⟩
        have hcast : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
          have : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [hcast]
        linear_combination hw - hwk
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓ) hcos) hζw)
        hfe.symm
  · rcases le_or_gt 1 s.re with h1 | h1
    · exact riemannZeta_ne_zero_of_one_le_re h1 hz
    · exact h s hgt h1 hz

/-! ## Resultados finais -/

/-- **A ponte B1, provada**: `D_N → 0 ⇒ RH`. Isto é exatamente `BaezDuarteCriterion`. -/
theorem baezDuarteCriterion : BaezDuarteCriterion :=
  fun hD => riemannHypothesis_of_strip fun _ hs0 hs1 => zeta_ne_zero_strip hD hs0 hs1

/-- RH a partir de `inf_N D_N = 0` — **sem nenhuma ponte**. -/
theorem riemann_of_iInf_zero (h : ⨅ N, DN N = 0) : RiemannHypothesis :=
  baezDuarteCriterion (O1_iff_iInf_zero.mpr h)

/-- RH a partir da exclusão do estado `finito` para `D_N` — sem pontes. -/
theorem riemann_of_not_finito
    (h : ¬ ATK.IndeterminacyStates.Comporta atTop DN ATK.IndeterminacyStates.Estado7.finito) :
    RiemannHypothesis :=
  baezDuarteCriterion (ATK.RiemannStates.O1_iff_nao_finito.mpr h)

/-- O condicional original, agora com **uma** hipótese só (a obrigação aberta O1). -/
theorem riemann_of_uniformLogBound (h : UniformLogBound) : RiemannHypothesis :=
  riemann_conditional baezDuarteCriterion h


/-- Terminal RH reduction using the actual concrete residual sequence. -/
theorem riemann_of_unbounded_relative_loss
    (h : ∀ B : ℝ, ∃ N : ℕ,
      B < ∑ n ∈ Finset.range N, (1 - DN (n+1) / DN n)) :
    RiemannHypothesis :=
  riemann_of_iInf_zero (ATK.RiemannConcrete.DN_iInf_zero_of_unbounded_relative_loss h)

#print axioms riemann_of_unbounded_relative_loss


/-- Exact consumer of the concrete finite compression/error budget. The
    error budget may diverge, provided it is negligible relative to the
    cumulative compression on arbitrarily accurate finite checkpoints. -/
theorem riemann_of_weighted_error_budget (a e : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hr : ∀ n, DN (n+1) ≤ (1-a n) * DN n + e n)
    (hbudget : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      DN 0 + ∑ n ∈ Finset.range N, e n <
        ε * (1 + ∑ n ∈ Finset.range N, a n)) :
    RiemannHypothesis :=
  riemann_of_iInf_zero
    (ATK.RiemannConcrete.DN_iInf_zero_of_weighted_error_budget a e ha hr hbudget)

#print axioms riemann_of_weighted_error_budget


/-- Only the quantitative budget remains; local error and recurrence
    are characteristics of the actual DN and no longer inputs. -/
theorem riemann_of_exact_error_budget (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hbudget : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      DN 0 + ∑ n ∈ Finset.range N, ATK.RiemannConcrete.DN_exactError a n <
        ε * (1 + ∑ n ∈ Finset.range N, a n)) :
    RiemannHypothesis :=
  riemann_of_iInf_zero
    (ATK.RiemannConcrete.DN_iInf_zero_of_exact_error_budget a ha hbudget)

#print axioms riemann_of_exact_error_budget


/-- Preserve the complex phase on the reciprocal tail. Unlike the
    absolute-value integral, this keeps the exact denominator 1-s. -/
theorem mellin_tail_complex_exact {N : ℕ} (c : Fin N → ℝ) {s : ℂ}
    (hs : s.re < 1) :
    (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s-1) • (res c t : ℂ)) =
      -(tailS c : ℂ)/(1-s) := by
  have hpt : ∀ t ∈ Ioi (1 : ℝ), (t : ℂ) ^ (s-1) • (res c t : ℂ) =
      -(tailS c : ℂ) * (t : ℂ) ^ (s-2) := by
    intro t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have htc : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    rw [res_of_gt_one c ht,ofReal_div,ofReal_neg,smul_eq_mul,
      show s-1=(s-2)+1 by ring,cpow_add _ _ htc,cpow_one]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,integral_const_mul,
    integral_Ioi_cpow_of_lt (by simp; linarith : (s-2).re < -1) zero_lt_one]
  simp only [ofReal_one,one_cpow]
  have hsne : 1-s ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hsne' : s-2+1 ≠ 0 := by
    intro h
    apply hsne
    linear_combination -h
  field_simp
  ring

/-- Exact head/tail energy estimate with cancellation of complex phase
    preserved on the tail. -/
theorem key_ineq_complex_tail {N : ℕ} (c : Fin N → ℝ) {s : ℂ}
    (hs0 : 1/2 < s.re) (hs1 : s.re < 1) (hz : riemannZeta s = 0)
    {l : ℝ} (hl : 0 < l) :
    1 / ‖s‖ ≤ (l * residualSq N c +
      (1/(2*s.re-1) + (1/‖1-s‖)^2)/l)/2 := by
  obtain ⟨hconv,hval⟩ := mellin_res c (by linarith) hs1 hz
  have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => absurd hx2 (not_lt.mpr hx1.2)
  have hH : IntegrableOn (fun t : ℝ => (t:ℂ)^(s-1) • (res c t:ℂ)) (Ioc 0 1) :=
    hconv.mono_set Ioc_subset_Ioi_self
  have hT : IntegrableOn (fun t : ℝ => (t:ℂ)^(s-1) • (res c t:ℂ)) (Ioi 1) :=
    hconv.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsplit := setIntegral_union hdisj measurableSet_Ioi hH hT
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hsplit
  change (∫ t in Ioi (0:ℝ), (t:ℂ)^(s-1) • (res c t:ℂ)) = 1/s at hval
  rw [hsplit,mellin_tail_complex_exact c hs1] at hval
  have htri := norm_add_le
    (∫ t in Ioc (0:ℝ) 1, (t:ℂ)^(s-1) • (res c t:ℂ))
    (-(tailS c:ℂ)/(1-s))
  rw [hval,norm_div,norm_one] at htri
  rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs] at htri
  have hnorm : ‖∫ t in Ioc (0:ℝ) 1, (t:ℂ)^(s-1) • (res c t:ℂ)‖ ≤
      ∫ t in Ioc (0:ℝ) 1, t^(s.re-1)*|res c t| := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only
    rw [norm_smul,norm_cpow_eq_rpow_re_of_pos ht.1,sub_re,one_re,Complex.norm_real,Real.norm_eq_abs]
  have hw : IntegrableOn (fun t => t^(s.re-1)*|res c t|) (Ioc 0 1) := by
    refine IntegrableOn.congr_fun (Integrable.norm hH) (fun t ht => ?_) measurableSet_Ioc
    try simp only
    rw [norm_smul,norm_cpow_eq_rpow_re_of_pos ht.1,sub_re,one_re,Complex.norm_real,Real.norm_eq_abs]
  have hh := integral_head_energy_le c hs0 hl hw
  have ht := amgm (a := |tailS c|) (b := 1/‖1-s‖) hl
  rw [sq_abs] at ht
  have he := residualSq_head_tail_exact c
  have hdiv : |tailS c|/‖1-s‖ = (1/‖1-s‖)*|tailS c| := by ring
  rw [hdiv] at htri
  have hlin : 1/(l*(2*s.re-1)) = (1/(2*s.re-1))/l := by
    have hs : 2*s.re-1 ≠ 0 := by linarith
    field_simp
  rw [hlin] at hh
  calc 1/‖s‖ ≤ ‖∫ t in Ioc (0:ℝ) 1, (t:ℂ)^(s-1) • (res c t:ℂ)‖ +
        (1/‖1-s‖)*|tailS c| := htri
    _ ≤ (∫ t in Ioc (0:ℝ) 1, t^(s.re-1)*|res c t|) +
        (1/‖1-s‖)*|tailS c| := add_le_add hnorm le_rfl
    _ ≤ _ := add_le_add hh ht
    _ = _ := by rw [he,add_div]; ring

#print axioms mellin_tail_complex_exact
#print axioms key_ineq_complex_tail

end ATK.BaezDuarteBridge

#print axioms ATK.BaezDuarteBridge.chi_complex
#print axioms ATK.BaezDuarteBridge.hasMellin_chi
#print axioms ATK.BaezDuarteBridge.residualSq_eq_res
#print axioms ATK.BaezDuarteBridge.integrable_res_sq
#print axioms ATK.BaezDuarteBridge.mellin_res
#print axioms ATK.BaezDuarteBridge.norm_mellin_le
#print axioms ATK.BaezDuarteBridge.rho_of_gt_one
#print axioms ATK.BaezDuarteBridge.res_of_gt_one
#print axioms ATK.BaezDuarteBridge.integral_tail_sq
#print axioms ATK.BaezDuarteBridge.tailS_sq_le
#print axioms ATK.BaezDuarteBridge.integral_tail_weighted
#print axioms ATK.BaezDuarteBridge.amgm
#print axioms ATK.BaezDuarteBridge.integral_rpow_Ioc
#print axioms ATK.BaezDuarteBridge.integrableOn_rpow_Ioc
#print axioms ATK.BaezDuarteBridge.integral_head_le
#print axioms ATK.BaezDuarteBridge.key_ineq
#print axioms ATK.BaezDuarteBridge.zeta_ne_zero_strip
#print axioms ATK.BaezDuarteBridge.riemannHypothesis_of_strip
#print axioms ATK.BaezDuarteBridge.baezDuarteCriterion
#print axioms ATK.BaezDuarteBridge.riemann_of_iInf_zero
#print axioms ATK.BaezDuarteBridge.riemann_of_not_finito
#print axioms ATK.BaezDuarteBridge.riemann_of_uniformLogBound

open MeasureTheory Set
namespace ATK.BaezDuarteBridge
open ATK.Conditional.Riemann ATK.RiemannFaithful
/-- Arithmetic floor on every reciprocal cell, including its right endpoint.
    No replacement of fractional values by their mean. -/
theorem floor_div_on_cell (d k : ℕ) (hd : 0 < d) {x : ℝ}
    (hx : (k:ℝ) ≤ x ∧ x < (k:ℝ)+1) :
    ⌊x/(d:ℝ)⌋ = (↑(k/d):ℤ) := by
  rw [Int.floor_eq_iff]
  push_cast
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hq : ((k/d:ℕ):ℝ)*(d:ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.div_mul_le_self k d
  have hq' : k+1 ≤ (k/d+1)*d := by
    have h := Nat.mod_add_div k d
    have hlt := Nat.mod_lt k hd
    rw [Nat.add_mul, one_mul]
    rw [Nat.mul_comm (k/d) d]
    omega
  have hq'' : (k:ℝ)+1 ≤ (((k/d:ℕ):ℝ)+1)*(d:ℝ) := by exact_mod_cast hq'
  exact ⟨(le_div_iff₀ hd').2 (hq.trans hx.1), (div_lt_iff₀ hd').2 (hx.2.trans_le hq'')⟩

theorem rho_cell_exact (d k : ℕ) (hd : 0 < d) {t : ℝ}
    (ht : 0 < t) (hcell : (k:ℝ) ≤ 1/t ∧ 1/t < (k:ℝ)+1) :
    rho d t = (1/(d:ℝ)) / t - ((k/d:ℕ):ℝ) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold rho Int.fract
  have h : 1 / ((d:ℝ)*t) = (1/t)/(d:ℝ) := by field_simp
  rw [h, floor_div_on_cell d k hd hcell]
  push_cast
  rw [h.symm]
  congr 1
  field_simp

theorem rho_product_cell_exact (i j k : ℕ) (hi : 0 < i) (hj : 0 < j) {t : ℝ}
    (ht : 0 < t) (hc : (k:ℝ) ≤ 1/t ∧ 1/t < (k:ℝ)+1) :
    rho i t * rho j t =
    (1/((i:ℝ)*(j:ℝ))) / t^2 -
      (((k/i:ℕ):ℝ)/(j:ℝ)+((k/j:ℕ):ℝ)/(i:ℝ))/t +
      ((k/i:ℕ):ℝ)*((k/j:ℕ):ℝ) := by
  rw [rho_cell_exact i k hi ht hc, rho_cell_exact j k hj ht hc]
  have hi' : (i:ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  field_simp [ht.ne'] <;> ring

/-- Every genuine Gram coefficient is integrable; the oscillatory near-origin
    part can be kept as an exact interval integral. -/
theorem gram_product_integrable (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    IntegrableOn (fun t => rho i t * rho j t) (Ioi (0:ℝ)) := by
  have hs (k : ℕ) (hk : 0 < k) :
      IntegrableOn (fun t => rho k t^2) (Ioi (0:ℝ)) :=
    integrableOn_sq_of_bounds (measurable_rho k) (B := 1)
      (fun t _ => by rw [abs_of_nonneg (rho_nonneg k t)]; exact rho_le_one k t)
      (fun t ht => by rw [abs_of_nonneg (rho_nonneg k t), one_mul]; exact rho_le_inv hk (lt_trans zero_lt_one ht))
  refine Integrable.mono' ((hs i hi).add (hs j hj)) ((measurable_rho i).mul (measurable_rho j)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => by
    change |rho i t * rho j t| ≤ rho i t ^ 2 + rho j t ^ 2
    rw [abs_of_nonneg (mul_nonneg (rho_nonneg i t) (rho_nonneg j t))]
    nlinarith [sq_nonneg (rho i t-rho j t)]

/-- An infinite sequence of reciprocal cells is retained, not treated as
    zero.  Its actual contribution is rigorously between 0 and 1/M. -/
theorem gram_reciprocal_tail_bound (i j M : ℕ) (hi : 0 < i) (hj : 0 < j) (hM : 0 < M) :
    0 ≤ (∫ t in Ioc (0:ℝ) (1/(M:ℝ)), rho i t * rho j t) ∧
    (∫ t in Ioc (0:ℝ) (1/(M:ℝ)), rho i t * rho j t) ≤ 1/(M:ℝ) := by
  constructor
  · exact setIntegral_nonneg measurableSet_Ioc (fun t _ => mul_nonneg (rho_nonneg i t) (rho_nonneg j t))
  · have hs : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (0:ℝ) (1/(M:ℝ))) := integrableOn_const measure_Ioc_lt_top.ne
    have h := setIntegral_mono_on ((gram_product_integrable i j hi hj).mono_set Ioc_subset_Ioi_self) hs
      measurableSet_Ioc (fun t _ => by
        calc rho i t * rho j t ≤ 1 * 1 := mul_le_mul (rho_le_one i t) (rho_le_one j t) (rho_nonneg j t) zero_le_one
             _ = 1 := by ring)
    simpa [setIntegral_const, Real.volume_Ioc, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(M:ℝ))] using h

#print axioms floor_div_on_cell
#print axioms rho_cell_exact
#print axioms rho_product_cell_exact
#print axioms gram_product_integrable
#print axioms gram_reciprocal_tail_bound
end ATK.BaezDuarteBridge

open MeasureTheory Set
namespace ATK.BaezDuarteBridge
open ATK.Conditional.Riemann ATK.RiemannFaithful

theorem reciprocal_cell_coordinates (k : ℕ) (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Ioc (1/((k:ℝ)+1)) (1/(k:ℝ))) :
    0 < t ∧ (k:ℝ) ≤ 1/t ∧ 1/t < (k:ℝ)+1 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp : (0:ℝ) < (k:ℝ)+1 := by positivity
  have ht0 : 0 < t := lt_trans (by positivity) ht.1
  refine ⟨ht0, (le_div_iff₀ ht0).2 ?_, (div_lt_iff₀ ht0).2 ?_⟩
  · simpa [mul_comm] using (le_div_iff₀ hk').1 ht.2
  · simpa [mul_comm] using (div_lt_iff₀ hp).1 ht.1

/-- Exact Gram entry on a reciprocal cell. The logarithmic mixed term
    is retained with its negative sign, not approximated or truncated. -/
theorem gram_cell_integral_exact (i j k : ℕ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    (∫ t in Ioc (1/((k:ℝ)+1)) (1/(k:ℝ)), rho i t * rho j t) =
      1/((i:ℝ)*(j:ℝ)) -
      (((k/i:ℕ):ℝ)/(j:ℝ) + ((k/j:ℕ):ℝ)/(i:ℝ)) * Real.log (((k:ℝ)+1)/(k:ℝ)) +
      ((k/i:ℕ):ℝ)*((k/j:ℕ):ℝ) / ((k:ℝ)*((k:ℝ)+1)) := by
  let a : ℝ := 1/((k:ℝ)+1)
  let b : ℝ := 1/(k:ℝ)
  let A : ℝ := 1/((i:ℝ)*(j:ℝ))
  let B : ℝ := ((k/i:ℕ):ℝ)/(j:ℝ)+((k/j:ℕ):ℝ)/(i:ℝ)
  let C : ℝ := ((k/i:ℕ):ℝ)*((k/j:ℕ):ℝ)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a ≤ b := by dsimp [a,b]; exact one_div_le_one_div_of_le hk' (by linarith)
  have hzero : (0:ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun h => (not_le_of_gt ha) h.1
  have h1 : IntervalIntegrable (fun t : ℝ => t^(-2:ℝ)) volume a b :=
    ContinuousOn.intervalIntegrable (fun t ht => (Real.continuousAt_rpow_const t (-2) (Or.inl (fun h => hzero (h ▸ ht)))).continuousWithinAt)
  have h2 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ (fun t ht h => hzero (h ▸ ht)))
  have he : (∫ t in Ioc a b, rho i t * rho j t) =
    ∫ t in Ioc a b, A*t^(-2:ℝ)-B*t⁻¹+C := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    obtain ⟨ht0,hc⟩ := reciprocal_cell_coordinates k hk ht
    change rho i t * rho j t = A*t^(-2:ℝ)-B*t⁻¹+C
    rw [rho_product_cell_exact i j k hi hj ht0 hc, Real.rpow_neg ht0.le, Real.rpow_two]
    dsimp [A,B,C]; ring
  change (∫ t in Ioc a b, rho i t*rho j t) = A-B*Real.log (((k:ℝ)+1)/(k:ℝ))+C/((k:ℝ)*((k:ℝ)+1))
  rw [he, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_add ((h1.const_mul A).sub (h2.const_mul B)) intervalIntegrable_const,
      intervalIntegral.integral_sub (h1.const_mul A) (h2.const_mul B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num,hzero⟩), integral_inv hzero, intervalIntegral.integral_const]
  have hpow : ((b ^ ((-2:ℝ)+1) - a ^ ((-2:ℝ)+1)) / ((-2:ℝ)+1)) = 1 := by
    norm_num
    rw [Real.rpow_neg_one,Real.rpow_neg_one]
    dsimp [a,b]; field_simp
    <;> ring
  rw [hpow, mul_one]
  have hrat : b/a = ((k:ℝ)+1)/(k:ℝ) := by dsimp [a,b]; field_simp
  rw [hrat]
  have hw : b-a = 1/((k:ℝ)*((k:ℝ)+1)) := by dsimp [a,b]; field_simp; ring
  rw [hw, smul_eq_mul]
  ring

#print axioms reciprocal_cell_coordinates
#print axioms gram_cell_integral_exact
end ATK.BaezDuarteBridge

open MeasureTheory Set Filter Topology
namespace ATK.BaezDuarteBridge
open ATK.Conditional.Riemann ATK.RiemannFaithful

/-- Exact finite cut of the genuine interior Gram entry: the residual
    integral is retained separately, even if very small. -/
theorem gram_head_cells_exact (i j M : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (∫ t in Ioc (1/((M:ℝ)+1)) 1, rho i t * rho j t) =
      ∑ k ∈ Finset.range M, ∫ t in Ioc (1/((k:ℝ)+2)) (1/((k:ℝ)+1)), rho i t * rho j t := by
  induction M with
  | zero => simp
  | succ M ih =>
    let a : ℝ := 1/((M:ℝ)+2)
    let b : ℝ := 1/((M:ℝ)+1)
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have hab : a ≤ b := by dsimp [a,b]; apply one_div_le_one_div_of_le <;> linarith
    have hb1 : b ≤ 1 := by dsimp [b]; rw [div_le_iff₀ (by positivity)]; nlinarith
    have h := gram_product_integrable i j hi hj
    have hu := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl : Disjoint (Ioc a b) (Ioc b 1))
      measurableSet_Ioc
      (h.mono_set (fun t ht => lt_trans ha ht.1))
      (h.mono_set (fun t ht => lt_trans hb ht.1))
    rw [Ioc_union_Ioc_eq_Ioc hab hb1] at hu
    rw [Finset.sum_range_succ, ← ih]
    push_cast
    rw [show (↑M : ℝ) + 1 + 1 = (↑M : ℝ) + 2 by ring]
    change (∫ t in Ioc a 1, rho i t*rho j t) = (∫ t in Ioc b 1, rho i t*rho j t) + ∫ t in Ioc a b, rho i t*rho j t
    rw [hu, add_comm]

theorem gram_infinite_tail_exact (i j M : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (∫ t in Ioc (0:ℝ) 1, rho i t * rho j t) =
      (∑ k ∈ Finset.range M, ∫ t in Ioc (1/((k:ℝ)+2)) (1/((k:ℝ)+1)), rho i t * rho j t) +
      (∫ t in Ioc (0:ℝ) (1/((M:ℝ)+1)), rho i t * rho j t) := by
  let b : ℝ := 1/((M:ℝ)+1)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by dsimp [b]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have h := gram_product_integrable i j hi hj
  have hu := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl : Disjoint (Ioc (0:ℝ) b) (Ioc b 1)) measurableSet_Ioc
    (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (fun t ht => lt_trans hb ht.1))
  rw [Ioc_union_Ioc_eq_Ioc hb.le hb1] at hu
  rw [hu, add_comm, gram_head_cells_exact i j M hi hj]

/-- Quantitative convergence of the actual infinite cell series, no
    assumption that a finite truncation is the exact full value. -/
theorem gram_cell_series_error (i j M : ℕ) (hi : 0 < i) (hj : 0 < j) :
    0 ≤ ((∫ t in Ioc (0:ℝ) 1, rho i t*rho j t) -
      ∑ k ∈ Finset.range M, ∫ t in Ioc (1/((k:ℝ)+2)) (1/((k:ℝ)+1)), rho i t*rho j t) ∧
    ((∫ t in Ioc (0:ℝ) 1, rho i t*rho j t) -
      ∑ k ∈ Finset.range M, ∫ t in Ioc (1/((k:ℝ)+2)) (1/((k:ℝ)+1)), rho i t*rho j t) ≤ 1/((M:ℝ)+1) := by
  rw [gram_infinite_tail_exact i j M hi hj]
  simp only [add_sub_cancel_left]
  simpa using gram_reciprocal_tail_bound i j (M+1) hi hj (Nat.succ_pos M)

#print axioms gram_head_cells_exact
#print axioms gram_infinite_tail_exact
#print axioms gram_cell_series_error
end ATK.BaezDuarteBridge

open MeasureTheory Set Filter
namespace ATK.BaezDuarteBridge
open ATK.Conditional.Riemann ATK.RiemannFaithful

/-- The true near-origin Gram tail is not an exact zero at any finite
    positive cutoff. A common-multiple cell supplies positive measure. -/
theorem gram_reciprocal_tail_pos (i j M : ℕ) (hi : 0 < i) (hj : 0 < j) (hM : 0 < M) :
    0 < ∫ t in Ioc (0:ℝ) (1/(M:ℝ)), rho i t*rho j t := by
  let k := i*j*M
  have hk : 0 < k := by dsimp [k]; positivity
  have hkM : M ≤ k := by dsimp [k]; exact Nat.le_mul_of_pos_left M (Nat.mul_pos hi hj)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkM' : (M:ℝ) ≤ (k:ℝ) := by exact_mod_cast hkM
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hdi : i ∣ k := ⟨j*M, by dsimp [k]; ring⟩
  have hdj : j ∣ k := ⟨i*M, by dsimp [k]; ring⟩
  have hqi : k/i*i = k := Nat.div_mul_cancel hdi
  have hqj : k/j*j = k := Nat.div_mul_cancel hdj
  have hqi' : ((k/i:ℕ):ℝ)*(i:ℝ) = (k:ℝ) := by exact_mod_cast hqi
  have hqj' : ((k/j:ℕ):ℝ)*(j:ℝ) = (k:ℝ) := by exact_mod_cast hqj
  have hs : Ioo (1/((k:ℝ)+1)) (1/(k:ℝ)) ⊆
      Function.support (fun t => rho i t*rho j t) ∩ Ioc 0 (1/(M:ℝ)) := by
    intro t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    have hkt : (k:ℝ) < 1/t := by
      apply (lt_div_iff₀ ht0).2
      simpa [mul_comm] using (lt_div_iff₀ hk').1 ht.2
    have htk : 1/t < (k:ℝ)+1 := by
      apply (div_lt_iff₀ ht0).2
      simpa [mul_comm] using (div_lt_iff₀ (by positivity : 0 < (k:ℝ)+1)).1 ht.1
    have hpos (d : ℕ) (hd : 0 < d) (hq : ((k/d:ℕ):ℝ)*(d:ℝ) = (k:ℝ)) :
        0 < rho d t := by
      rw [rho_cell_exact d k hd ht0 ⟨hkt.le,htk⟩]
      have hd' : (0:ℝ) < d := by exact_mod_cast hd
      rw [sub_pos]
      apply (lt_div_iff₀ ht0).2
      have h := (lt_div_iff₀ ht0).1 hkt
      apply (lt_div_iff₀ hd').2
      nlinarith
    refine ⟨(mul_pos (hpos i hi hqi') (hpos j hj hqj')).ne', ht0, ?_⟩
    exact ht.2.le.trans (one_div_le_one_div_of_le hM' hkM')
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ ((gram_product_integrable i j hi hj).mono_set Ioc_subset_Ioi_self)]
  · have hlen : 1/((k:ℝ)+1) < 1/(k:ℝ) :=
      one_div_lt_one_div_of_lt hk' (by linarith)
    calc (0:ENNReal) < volume (Ioo (1/((k:ℝ)+1)) (1/(k:ℝ))) := by
          rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
      _ ≤ _ := measure_mono hs
  · exact Filter.Eventually.of_forall fun t => mul_nonneg (rho_nonneg i t) (rho_nonneg j t)
#print axioms gram_reciprocal_tail_pos
end ATK.BaezDuarteBridge

open MeasureTheory Set Filter Topology
namespace ATK.BaezDuarteBridge
open ATK.Conditional.Riemann ATK.RiemannFaithful

theorem gram_cell_series_strict_error (i j M : ℕ) (hi : 0 < i) (hj : 0 < j) :
    0 < ((∫ t in Ioc (0:ℝ) 1, rho i t*rho j t) -
      ∑ k ∈ Finset.range M, ∫ t in Ioc (1/((k:ℝ)+2)) (1/((k:ℝ)+1)), rho i t*rho j t) := by
  rw [gram_infinite_tail_exact i j M hi hj, add_sub_cancel_left]
  simpa using gram_reciprocal_tail_pos i j (M+1) hi hj (Nat.succ_pos M)

/-- The infinite series itself is certified, not only a finite sample.
    Integral value equals the countable sum with an explicit oriented error. -/
theorem gram_cell_hasSum (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    HasSum (fun k : ℕ => ∫ t in Ioc (1/((k:ℝ)+2)) (1/((k:ℝ)+1)), rho i t*rho j t)
      (∫ t in Ioc (0:ℝ) 1, rho i t*rho j t) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => setIntegral_nonneg measurableSet_Ioc
    (fun t _ => mul_nonneg (rho_nonneg i t) (rho_nonneg j t)))]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro M
  have h := gram_cell_series_error i j M hi hj
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [h.1])]
  linarith [h.2]

/-- All summands of the genuine interior Gram matrix, with exact
    arithmetic and signed mixed term. The index k+1 is never zero. -/
theorem gram_closed_formula_hasSum (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    HasSum (fun k : ℕ =>
      1/((i:ℝ)*(j:ℝ)) -
      ((((k+1)/i:ℕ):ℝ)/(j:ℝ) + (((k+1)/j:ℕ):ℝ)/(i:ℝ)) *
        Real.log (((k:ℝ)+2)/((k:ℝ)+1)) +
      (((k+1)/i:ℕ):ℝ)*(((k+1)/j:ℕ):ℝ) / (((k:ℝ)+1)*((k:ℝ)+2)))
      (∫ t in Ioc (0:ℝ) 1, rho i t*rho j t) := by
  have h := gram_cell_hasSum i j hi hj
  have he : (fun k : ℕ => ∫ t in Ioc (1/((k:ℝ)+2)) (1/((k:ℝ)+1)), rho i t*rho j t) =
      (fun k : ℕ =>
      1/((i:ℝ)*(j:ℝ)) -
      ((((k+1)/i:ℕ):ℝ)/(j:ℝ) + (((k+1)/j:ℕ):ℝ)/(i:ℝ)) *
        Real.log (((k:ℝ)+2)/((k:ℝ)+1)) +
      (((k+1)/i:ℕ):ℝ)*(((k+1)/j:ℕ):ℝ) / (((k:ℝ)+1)*((k:ℝ)+2))) := by
    funext k
    have hh := gram_cell_integral_exact i j (k+1) hi hj (Nat.succ_pos k)
    push_cast at hh
    rw [show (↑k:ℝ)+1+1 = (↑k:ℝ)+2 by ring] at hh
    exact hh
  rw [he] at h
  exact h

#print axioms gram_cell_series_strict_error
#print axioms gram_cell_hasSum
#print axioms gram_closed_formula_hasSum
end ATK.BaezDuarteBridge

open MeasureTheory Set Filter Topology
namespace ATK.BaezDuarteBridge
open ATK.Conditional.Riemann ATK.RiemannFaithful

/-- Exact contribution of t>1 to every genuine Gram entry. -/
theorem gram_outer_tail_exact (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (∫ t in Ioi (1:ℝ), rho i t*rho j t) = 1/((i:ℝ)*(j:ℝ)) := by
  have hpt : ∀ t ∈ Ioi (1:ℝ), rho i t*rho j t =
      (1/((i:ℝ)*(j:ℝ)))*t^(-2:ℝ) := by
    intro t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    rw [rho_of_gt_one hi ht1, rho_of_gt_one hj ht1, Real.rpow_neg ht0.le, Real.rpow_two]
    field_simp <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

theorem gram_full_exact (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (∫ t in Ioi (0:ℝ), rho i t*rho j t) =
      (∑' k : ℕ, ∫ t in Ioc (1/((k:ℝ)+2)) (1/((k:ℝ)+1)), rho i t*rho j t) +
      1/((i:ℝ)*(j:ℝ)) := by
  have hg := gram_product_integrable i j hi hj
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi le_rfl :
      Disjoint (Ioc (0:ℝ) 1) (Ioi 1)) measurableSet_Ioi
      (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hsplit
  rw [hsplit, gram_outer_tail_exact i j hi hj, (gram_cell_hasSum i j hi hj).tsum_eq]

/-- Real finite cuts have strictly positive remainder; no finite index
    may classify the true Gram tail as an exact zero. -/
theorem gram_full_cut_error (i j M : ℕ) (hi : 0 < i) (hj : 0 < j) :
    let E := (∫ t in Ioi (0:ℝ), rho i t*rho j t) -
      ((∑ k ∈ Finset.range M, ∫ t in Ioc (1/((k:ℝ)+2)) (1/((k:ℝ)+1)), rho i t*rho j t) +
       1/((i:ℝ)*(j:ℝ)))
    0 < E ∧ E ≤ 1/((M:ℝ)+1) := by
  dsimp only
  rw [gram_full_exact i j hi hj, (gram_cell_hasSum i j hi hj).tsum_eq]
  constructor
  · linarith [gram_cell_series_strict_error i j M hi hj]
  · linarith [(gram_cell_series_error i j M hi hj).2]

#print axioms gram_outer_tail_exact
#print axioms gram_full_exact
#print axioms gram_full_cut_error
end ATK.BaezDuarteBridge

open MeasureTheory Set Filter
namespace ATK.BaezDuarteBridge
open ATK.Conditional.Riemann ATK.RiemannFaithful

/-- The genuine residual correlation is obtained from the actual Gram entries
    and projection data. All coefficients and cross terms are preserved. -/
theorem residual_corr_exact_from_gram {N : ℕ} (c : Fin N → ℝ) (j : ℕ) (hj : 0 < j) :
    (∫ t in Ioi (0:ℝ), res c t * rho j t) =
      (∫ t in Ioi (0:ℝ), chi t * rho j t) -
      ∑ k : Fin N, c k *
      ((∑' l : ℕ, ∫ t in Ioc (1/((l:ℝ)+2)) (1/((l:ℝ)+1)), rho (k.val+1) t*rho j t) +
        1/(((k.val:ℝ)+1)*(j:ℝ))) := by
  have hj2 : IntegrableOn (fun t => rho j t^2) (Ioi (0:ℝ)) :=
    gram_product_integrable j j hj hj |>.congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hchi : IntegrableOn (fun t => chi t*rho j t) (Ioi (0:ℝ)) := by
    refine Integrable.mono' (integrable_chi_sq.add hj2) (measurable_chi.mul (measurable_rho j)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      change |chi t*rho j t| ≤ chi t^2+rho j t^2
      rw [abs_of_nonneg (mul_nonneg (chi_nonneg t) (rho_nonneg j t))]
      nlinarith [sq_nonneg (chi t-rho j t)]
  have hg : ∀ k : Fin N, IntegrableOn (fun t => c k*(rho (k.val+1) t*rho j t)) (Ioi (0:ℝ)) :=
    fun k => (gram_product_integrable (k.val+1) j (Nat.succ_pos _) hj).const_mul _
  have hpt : (fun t => res c t * rho j t) =
      fun t => chi t*rho j t - ∑ k : Fin N, c k*(rho (k.val+1) t*rho j t) := by
    funext t
    unfold res
    rw [sub_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hpt, integral_sub hchi (integrable_finsetSum _ (fun k _ => hg k)), integral_finsetSum _ (fun k _ => hg k)]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, gram_full_exact (k.val+1) j (Nat.succ_pos _) hj]
  push_cast
  rfl

#print axioms residual_corr_exact_from_gram
end ATK.BaezDuarteBridge

namespace ATK.BaezDuarteBridge
/-- Supply the already proved analytic bridge to the actual compression
    consumer. Only independent concrete unboundedness remains. -/
theorem compression_to_RH_native
    (h : ATK.RiemannConcrete.CompressionUnbounded) : RiemannHypothesis :=
  ATK.RiemannConcrete.compression_to_RH baezDuarteCriterion h
#print axioms compression_to_RH_native
end ATK.BaezDuarteBridge

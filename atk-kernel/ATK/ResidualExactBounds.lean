import ATK.ResidualMellinGuards

/-!
# ATK — Cotas exatas do resíduo de Báez–Duarte

Para todo vetor finito de coeficientes `c`, com `M = residualBound c = 1 + Σ|c_k|`:

* `|r(t)| ≤ M` para `t > 0` e `|r(t)| ≤ M/t` (`res_head_bound`, `res_inverse_bound`);
* `residualSq N c = ∫₀^∞ r² ≤ 2M²` (`residualSq_le_two_mul_sq`);
* `∫₀^∞ |r(t)| t^{σ-1} dt ≤ M/(σ(1-σ))` para `0 < σ < 1` (`mellin_abs_le`);
* na reta crítica, `∫₀^∞ |r(t)| t^{-1/2} dt ≤ 4M` (`mellin_abs_critical_le`).

São cotas de integrabilidade com constante explícita. Não dão decaimento de `D_N`:
pelo critério de Báez–Duarte, `D_N → 0` equivale à própria hipótese de Riemann.
-/

open MeasureTheory Set Real

namespace ATK.ResidualExactBounds
open ATK.Conditional.Riemann ATK.RiemannFaithful ATK.BaezDuarteBridge ATK.ResidualMellinGuards

theorem res_sq_head {N : ℕ} (c : Fin N → ℝ) (t : ℝ) :
    res c t ^ 2 ≤ residualBound c ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (res_head_bound c t) 2

theorem res_sq_tail {N : ℕ} (c : Fin N → ℝ) {t : ℝ} (ht : 0 < t) :
    res c t ^ 2 ≤ residualBound c ^ 2 * t ^ (-2 : ℝ) := by
  rw [← sq_abs]
  have h := pow_le_pow_left₀ (abs_nonneg _) (res_inverse_bound c ht) 2
  refine h.trans (le_of_eq ?_)
  rw [div_pow, Real.rpow_neg ht.le, div_eq_mul_inv]
  norm_cast

/-- `∫₀^∞ r² ≤ 2M²`. -/
theorem residualSq_le_two_mul_sq {N : ℕ} (c : Fin N → ℝ) :
    residualSq N c ≤ 2 * residualBound c ^ 2 := by
  set M := residualBound c
  have hI := integrable_res_sq c
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [residualSq_eq_res, hsplit,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hI.mono_set (by rw [hsplit]; exact subset_union_left))
      (hI.mono_set (by rw [hsplit]; exact subset_union_right))]
  have h1 : ∫ t in Ioc (0 : ℝ) 1, res c t ^ 2 ≤ M ^ 2 := by
    calc ∫ t in Ioc (0 : ℝ) 1, res c t ^ 2 ≤ ∫ _t in Ioc (0 : ℝ) 1, M ^ 2 :=
          setIntegral_mono_on (hI.mono_set (by rw [hsplit]; exact subset_union_left))
            (integrableOn_const (by simp)) measurableSet_Ioc
            (fun t _ => res_sq_head c t)
      _ = M ^ 2 := by simp
  have hint : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have h2 : ∫ t in Ioi (1 : ℝ), res c t ^ 2 ≤ M ^ 2 := by
    calc ∫ t in Ioi (1 : ℝ), res c t ^ 2 ≤ ∫ t in Ioi (1 : ℝ), M ^ 2 * t ^ (-2 : ℝ) :=
          setIntegral_mono_on (hI.mono_set (by rw [hsplit]; exact subset_union_right))
            (hint.const_mul _) measurableSet_Ioi
            (fun t ht => res_sq_tail c (zero_lt_one.trans ht))
      _ = M ^ 2 := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
          norm_num
  linarith

theorem abs_res_rpow_measurable {N : ℕ} (c : Fin N → ℝ) (a : ℝ) :
    AEStronglyMeasurable (fun t => |res c t| * t ^ a) volume :=
  (((continuous_abs.measurable.comp (res_measurable c))).mul (measurable_id.pow_const a)).aestronglyMeasurable

/-- Cota de Mellin em `0 < σ < 1`: `∫₀^∞ |r(t)| t^{σ-1} dt ≤ M/(σ(1-σ))`. -/
theorem mellin_abs_le {N : ℕ} (c : Fin N → ℝ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∫ t in Ioi (0 : ℝ), |res c t| * t ^ (σ - 1) ≤ residualBound c / (σ * (1 - σ)) := by
  set M := residualBound c
  have hM : 0 ≤ M := (residualBound_pos c).le
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  -- cabeça: `t^{σ-1}` é integrável em `(0,1]`
  have hhead : IntegrableOn (fun t : ℝ => t ^ (σ - 1)) (Ioc 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := σ - 1) (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp this
  have htail : IntegrableOn (fun t : ℝ => t ^ (σ - 2)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hb1 : ∀ t ∈ Ioc (0 : ℝ) 1, |res c t| * t ^ (σ - 1) ≤ M * t ^ (σ - 1) := fun t ht =>
    mul_le_mul_of_nonneg_right (res_head_bound c t) (Real.rpow_nonneg ht.1.le _)
  have hb2 : ∀ t ∈ Ioi (1 : ℝ), |res c t| * t ^ (σ - 1) ≤ M * t ^ (σ - 2) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    calc |res c t| * t ^ (σ - 1) ≤ (M / t) * t ^ (σ - 1) :=
          mul_le_mul_of_nonneg_right (res_inverse_bound c ht0) (Real.rpow_nonneg ht0.le _)
      _ = M * (t ^ (σ - 1) / t) := by ring
      _ = M * t ^ (σ - 2) := by
          rw [show σ - 2 = (σ - 1) - 1 by ring]
          exact congrArg (M * ·) (Real.rpow_sub_one ht0.ne' (σ - 1)).symm
  have hL1 : IntegrableOn (fun t => |res c t| * t ^ (σ - 1)) (Ioc 0 1) := by
    refine Integrable.mono' (hhead.const_mul M) (abs_res_rpow_measurable c _).restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.1.le _))]
    exact hb1 t ht
  have hL2 : IntegrableOn (fun t => |res c t| * t ^ (σ - 1)) (Ioi 1) := by
    refine Integrable.mono' (htail.const_mul M) (abs_res_rpow_measurable c _).restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (zero_lt_one.trans ht).le _))]
    exact hb2 t ht
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hL1 hL2]
  have e1 : ∫ t in Ioc (0 : ℝ) 1, M * t ^ (σ - 1) = M / σ := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith))]
    rw [show σ - 1 + 1 = σ by ring, Real.one_rpow, Real.zero_rpow hσ0.ne']
    field_simp
    norm_num
  have e2 : ∫ t in Ioi (1 : ℝ), M * t ^ (σ - 2) = M / (1 - σ) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    have h1σ : (1 - σ) ≠ 0 := by linarith
    rw [show σ - 2 + 1 = -(1 - σ) by ring]
    field_simp
  have i1 := setIntegral_mono_on hL1 (hhead.const_mul M) measurableSet_Ioc hb1
  have i2 := setIntegral_mono_on hL2 (htail.const_mul M) measurableSet_Ioi hb2
  have hsum : M / σ + M / (1 - σ) = M / (σ * (1 - σ)) := by
    have h1σ : (1 - σ) ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Na reta crítica: `∫₀^∞ |r(t)| t^{-1/2} dt ≤ 4M`. -/
theorem mellin_abs_critical_le {N : ℕ} (c : Fin N → ℝ) :
    ∫ t in Ioi (0 : ℝ), |res c t| * t ^ (-(1 / 2) : ℝ) ≤ 4 * residualBound c := by
  have h := mellin_abs_le c (σ := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num] at h
  refine h.trans (le_of_eq ?_)
  ring

end ATK.ResidualExactBounds

#print axioms ATK.ResidualExactBounds.residualSq_le_two_mul_sq
#print axioms ATK.ResidualExactBounds.mellin_abs_le
#print axioms ATK.ResidualExactBounds.mellin_abs_critical_le
open MeasureTheory Set Real
namespace ATK.ResidualExactBounds
open ATK.Conditional.Riemann ATK.RiemannFaithful ATK.BaezDuarteBridge ATK.ResidualMellinGuards

/-- The entire reciprocal tail beyond any positive cutoff B ≥ 1,
with its exact signed coefficient retained in tailS. -/
theorem residual_tail_at_exact {N : ℕ} (c : Fin N → ℝ) {B : ℝ} (hB : 1 ≤ B) :
    ∫ t in Ioi B, res c t ^ 2 = tailS c ^ 2 / B := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hpt : ∀ t ∈ Ioi B, res c t ^ 2 = tailS c ^ 2 * t ^ (-2 : ℝ) := by
    intro t ht
    have ht1 : 1 < t := hB.trans_lt ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [res_of_gt_one c ht1, Real.rpow_neg ht0.le, Real.rpow_two]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hB0]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg hB0.le, Real.rpow_one]
  ring

/-- In contrast to the reciprocal tail, only the short head is bounded.
No part of the energy is identified with the exact null class. -/
theorem residual_head_at_le {N : ℕ} (c : Fin N → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioc (0 : ℝ) a, res c t ^ 2 ≤ a * residualBound c ^ 2 := by
  calc
    _ ≤ ∫ _t in Ioc (0 : ℝ) a, residualBound c ^ 2 :=
      setIntegral_mono_on ((integrable_res_sq c).mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (by simp)) measurableSet_Ioc
        (fun t _ => res_sq_head c t)
    _ = _ := by simp [max_eq_left ha]

/-- All three components survive the change of integration window. -/
theorem residual_window_partition {N : ℕ} (c : Fin N → ℝ)
    {a B : ℝ} (ha : 0 ≤ a) (haB : a ≤ B) :
    residualSq N c =
      (∫ t in Ioc (0 : ℝ) a, res c t ^ 2) +
      (∫ t in Ioc a B, res c t ^ 2) +
      (∫ t in Ioi B, res c t ^ 2) := by
  have hr := integrable_res_sq c
  have hb : 0 ≤ B := ha.trans haB
  have hi1 : IntegrableOn (fun t => res c t ^ 2) (Ioc (0:ℝ) a) := hr.mono_set Ioc_subset_Ioi_self
  have hi2 := hr.mono_set (show Ioc a B ⊆ Ioi (0:ℝ) from fun t ht => ha.trans_lt ht.1)
  have hi3 := hr.mono_set (Ioi_subset_Ioi hb)
  have hd : Disjoint (Ioc (0:ℝ) a) (Ioc a B) :=
    Set.disjoint_left.mpr fun t h1 h2 => (not_lt_of_ge h1.2) h2.1
  have h12 := setIntegral_union hd measurableSet_Ioc hi1 hi2
  rw [Ioc_union_Ioc_eq_Ioc ha haB] at h12
  rw [residualSq_eq_res, ← Ioc_union_Ioi_eq_Ioi hb,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hr.mono_set Ioc_subset_Ioi_self) hi3, h12]

/-- Finite-window certified enclosure with exact reciprocal remainder,
valid for any finite-dimensional coefficient vector. -/
theorem residual_window_enclosure {N : ℕ} (c : Fin N → ℝ)
    {a B : ℝ} (ha : 0 ≤ a) (haB : a ≤ B) (hB : 1 ≤ B) :
    (∫ t in Ioc a B, res c t ^ 2) + tailS c ^ 2 / B ≤ residualSq N c ∧
    residualSq N c ≤ (∫ t in Ioc a B, res c t ^ 2) +
      tailS c ^ 2 / B + a * residualBound c ^ 2 := by
  have h := residual_window_partition c ha haB
  rw [residual_tail_at_exact c hB] at h
  have hhead := residual_head_at_le c ha
  have hn : 0 ≤ ∫ t in Ioc (0:ℝ) a, res c t ^ 2 :=
    integral_nonneg fun t => sq_nonneg _
  constructor <;> linarith

/-- The original spectral consumer now carries the exact energy window and
both residual boundaries, without an extra convergence assumption. -/
theorem spectral_window_enclosure {N : ℕ} (c : Fin N → ℝ)
    {a B : ℝ} (ha : 0 ≤ a) (haB : a ≤ B) (hB : 1 ≤ B) :
    (∫ t in Ioc a B, res c t ^ 2) + tailS c ^ 2 / B ≤
      (2 * π)⁻¹ * ∫ τ : ℝ, ATK.EspectralDN.espectro c τ ∧
    (2 * π)⁻¹ * ∫ τ : ℝ, ATK.EspectralDN.espectro c τ ≤
      (∫ t in Ioc a B, res c t ^ 2) + tailS c ^ 2 / B + a * residualBound c ^ 2 := by
  rw [← genuine_spectral_consumer c]
  exact residual_window_enclosure c ha haB hB

/-- Exact admissible head cutoff for a prescribed strictly positive
energy tolerance. The upper reciprocal tail is evaluated exactly, not dropped. -/
noncomputable def certifiedHeadCutoff {N : ℕ} (c : Fin N → ℝ) (ε : ℝ) : ℝ :=
  min 1 (ε / residualBound c ^ 2)

theorem certifiedHeadCutoff_pos {N : ℕ} (c : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < certifiedHeadCutoff c ε := by
  unfold certifiedHeadCutoff
  exact lt_min zero_lt_one (div_pos hε (pow_pos (residualBound_pos c) 2))

theorem residual_window_tolerance {N : ℕ} (c : Fin N → ℝ)
    {ε B : ℝ} (hε : 0 < ε) (hB : 1 ≤ B) :
    let a := certifiedHeadCutoff c ε
    let E := (∫ t in Ioc a B, res c t ^ 2) + tailS c ^ 2 / B
    E ≤ residualSq N c ∧ residualSq N c ≤ E + ε := by
  dsimp
  have ha := certifiedHeadCutoff_pos c hε
  have ha1 : certifiedHeadCutoff c ε ≤ 1 := min_le_left _ _
  have h := residual_window_enclosure c ha.le (ha1.trans hB) hB
  have hmul : certifiedHeadCutoff c ε * residualBound c ^ 2 ≤ ε :=
    (le_div_iff₀ (pow_pos (residualBound_pos c) 2)).mp (min_le_right _ _)
  exact ⟨h.1, by linarith [h.2, hmul]⟩

end ATK.ResidualExactBounds
#print axioms ATK.ResidualExactBounds.residual_tail_at_exact
#print axioms ATK.ResidualExactBounds.residual_head_at_le
#print axioms ATK.ResidualExactBounds.residual_window_partition
#print axioms ATK.ResidualExactBounds.residual_window_enclosure
#print axioms ATK.ResidualExactBounds.spectral_window_enclosure

#print axioms ATK.ResidualExactBounds.certifiedHeadCutoff
#print axioms ATK.ResidualExactBounds.certifiedHeadCutoff_pos
#print axioms ATK.ResidualExactBounds.residual_window_tolerance

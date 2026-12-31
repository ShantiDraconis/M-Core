import ATK.ReflectedZeroFieldXi
open Complex ComplexConjugate Filter Topology Set
namespace ATK.ReflectedZeroFieldLocal
open ATK.BaseRiemannXi ATK.ReflectedZeroField ATK.ReflectedZeroFieldXi
open ATK.ZeroClasses.Canonico ATK.ZeroClasses.CanonicoInteira ATK.ZeroClasses.LagariasHadamard
/-- O peso de um zero `(ρ, j)` na altura `t`. -/
noncomputable def wz (t : ℝ) (q : ZM) : ℝ := 1 / (1 + (t - (rZ q).im) ^ 2)

theorem wz_pos (t : ℝ) (q : ZM) : 0 < wz t q := by
  unfold wz
  positivity

theorem wz_le (t : ℝ) (q : ZM) : wz t q ≤ 2 * (1 + t ^ 2) * (1 / ‖rZ q‖ ^ 2) := by
  obtain ⟨_, h0, h1⟩ := q.1.2
  have hn : ‖rZ q‖ ^ 2 = (rZ q).re ^ 2 + (rZ q).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hpos : 0 < ‖rZ q‖ ^ 2 := by
    have := ZM_ne_zero q
    positivity
  have h2 : ‖rZ q‖ ^ 2 ≤ 2 * (1 + t ^ 2) * (1 + (t - (rZ q).im) ^ 2) := by
    rw [hn]
    nlinarith [sq_nonneg (2 * t - (rZ q).im), sq_nonneg (t * (t - (rZ q).im))]
  unfold wz
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hpos]
  linarith

theorem summable_wz (t : ℝ) : Summable (wz t) :=
  Summable.of_nonneg_of_le (fun q => (wz_pos t q).le) (wz_le t) (summable_ZM.mul_left _)

theorem wz_ge {t : ℝ} {q : ZM} (h : |(rZ q).im - t| ≤ 1) : 1 / 2 ≤ wz t q := by
  have hsq : (t - (rZ q).im) ^ 2 ≤ 1 := by
    have e : (t - (rZ q).im) ^ 2 = |(rZ q).im - t| ^ 2 := by
      rw [sq_abs]
      ring
    rw [e]
    nlinarith [abs_nonneg ((rZ q).im - t)]
  unfold wz
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem perto_finito (t : ℝ) : {q : ZM | |(rZ q).im - t| ≤ 1}.Finite := by
  have h := (summable_wz t).tendsto_cofinite_zero
  have hev : ∀ᶠ q in cofinite, wz t q < 1 / 2 := h.eventually (gt_mem_nhds (by norm_num))
  refine (Filter.eventually_cofinite.mp hev).subset fun q hq => ?_
  simp only [Set.mem_ofPred_eq, not_lt] at hq ⊢
  exact wz_ge hq

/-- Os zeros `(ρ, j)` com `|γ − t| ≤ 1`. -/
noncomputable def perto (t : ℝ) : Finset ZM := (perto_finito t).toFinset

theorem mem_perto {t : ℝ} {q : ZM} : q ∈ perto t ↔ |(rZ q).im - t| ≤ 1 := by
  simp [perto]


/-- Neither difference can vanish away from zeros of the genuine completed zeta. -/
theorem pair_denoms_nonzero {s : ℂ} (hξ : riemannXi s ≠ 0) (q : ZM) :
    (s.re-1/2-((rZ q).re-1/2))^2 + (s.im-(rZ q).im)^2 ≠ 0 ∧
    (s.re-1/2+((rZ q).re-1/2))^2 + (s.im-(rZ q).im)^2 ≠ 0 := by
  have hz : riemannXi (rZ q) = 0 := (xi_eq_zero_iff_Z _).mpr q.1.2
  constructor
  · intro h
    have hr : s.re = (rZ q).re := by nlinarith [sq_nonneg (s.im-(rZ q).im)]
    have hi : s.im = (rZ q).im := by nlinarith [sq_nonneg (s.re-1/2-((rZ q).re-1/2))]
    exact hξ (by rw [Complex.ext hr hi]; exact hz)
  · intro h
    have hr : 1-s.re = (rZ q).re := by nlinarith [sq_nonneg (s.im-(rZ q).im)]
    have hi : s.im = (rZ q).im := by nlinarith [sq_nonneg (s.re-1/2+((rZ q).re-1/2))]
    have he : 1-conj s = rZ q := Complex.ext (by simpa using hr) (by simpa using hi)
    have hw : riemannXi (1-conj s) ≠ 0 := by
      rw [riemannXi_one_sub, riemannXi_conj]
      exact (map_ne_zero _).mpr hξ
    exact hw (he ▸ hz)

/-- Every negative contribution is localized to a height window of radius 1/2. -/
theorem negative_term_local {s : ℂ} (hs : 1/2 < s.re) (hξ : riemannXi s ≠ 0) (q : ZM)
    (hn : fieldTerm s q < 0) : |(rZ q).im - s.im| < 1/2 := by
  obtain ⟨h₁,h₂⟩ := pair_denoms_nonzero hξ q
  have hx : 0 < s.re-1/2 := by linarith
  have h := (pair_negative_iff _ _ _ hx h₁ h₂).mp hn
  obtain ⟨_,h0,h1⟩ := q.1.2
  have ha : |(rZ q).re-1/2| < 1/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsqa : ((rZ q).re-1/2)^2 < (1/2:ℝ)^2 := by
    have hnon := abs_nonneg ((rZ q).re-1/2)
    nlinarith [sq_abs ((rZ q).re-1/2)]
  have hsqi : ((rZ q).im - s.im)^2 < (1/2:ℝ)^2 := by
    nlinarith [sq_nonneg (s.re-1/2)]
  exact abs_lt_of_sq_lt_sq hsqi (by norm_num)

theorem negative_support_finite {s : ℂ} (hs : 1/2 < s.re) (hξ : riemannXi s ≠ 0) :
    {q : ZM | fieldTerm s q < 0}.Finite := by
  refine (perto_finito s.im).subset fun q hq => ?_
  exact le_trans (negative_term_local hs hξ q hq).le (by norm_num)

/-- The full negative budget is a finite sum; the positive budget is still globally summable. -/
theorem negative_budget_finite {s : ℂ} (hs : 1/2 < s.re) (hξ : riemannXi s ≠ 0) :
    negativeBudget s = ∑ q ∈ perto s.im, (|fieldTerm s q|-fieldTerm s q)/2 := by
  classical
  unfold negativeBudget
  apply tsum_eq_sum
  intro q hq
  have hnon : 0 ≤ fieldTerm s q := by
    by_contra! hneg
    exact hq (mem_perto.mpr (le_trans (negative_term_local hs hξ q hneg).le (by norm_num)))
  rw [abs_of_nonneg hnon, sub_self, zero_div]

theorem pair_positive_right {s : ℂ} (hs : 1 ≤ s.re) (hξ : riemannXi s ≠ 0) (q : ZM) :
    0 < fieldTerm s q := by
  obtain ⟨h₁,h₂⟩ := pair_denoms_nonzero hξ q
  have hx : 0 < s.re-1/2 := by linarith
  apply (pair_positive_iff _ _ _ hx h₁ h₂).mpr
  obtain ⟨_,h0,h1⟩ := q.1.2
  have ha : |(rZ q).re-1/2| < 1/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hnon := abs_nonneg ((rZ q).re-1/2)
  have hsq : ((rZ q).re-1/2)^2 < (1/2:ℝ)^2 := by
    nlinarith [sq_abs ((rZ q).re-1/2)]
  have hx2 : (1/2:ℝ)^2 ≤ (s.re-1/2)^2 := by nlinarith
  nlinarith [sq_nonneg (s.im-(rZ q).im)]

theorem negative_budget_zero_right {s : ℂ} (hs : 1 ≤ s.re) : negativeBudget s = 0 := by
  unfold negativeBudget
  have he : (fun q : ZM => (|fieldTerm s q|-fieldTerm s q)/2) = fun _ : ZM => (0:ℝ) := by
    funext q
    rw [abs_of_pos (pair_positive_right hs (riemannXi_ne_zero_of_one_le_re hs) q), sub_self, zero_div]
  rw [he, tsum_zero]

noncomputable def halfWindow (t : ℝ) : Finset ZM := (perto t).filter
  (fun q => |(rZ q).im-t| < 1/2)

theorem negative_budget_half_window {s : ℂ} (hs : 1/2 < s.re) (hξ : riemannXi s ≠ 0) :
    negativeBudget s = ∑ q ∈ halfWindow s.im, (|fieldTerm s q|-fieldTerm s q)/2 := by
  classical
  unfold negativeBudget
  apply tsum_eq_sum
  intro q hq
  have hnon : 0 ≤ fieldTerm s q := by
    by_contra! hneg
    have hloc := negative_term_local hs hξ q hneg
    exact hq (Finset.mem_filter.mpr ⟨mem_perto.mpr (le_trans hloc.le (by norm_num)), hloc⟩)
  rw [abs_of_nonneg hnon, sub_self, zero_div]

end ATK.ReflectedZeroFieldLocal
#print axioms ATK.ReflectedZeroFieldLocal.summable_wz
#print axioms ATK.ReflectedZeroFieldLocal.perto_finito
#print axioms ATK.ReflectedZeroFieldLocal.pair_denoms_nonzero
#print axioms ATK.ReflectedZeroFieldLocal.negative_term_local
#print axioms ATK.ReflectedZeroFieldLocal.negative_support_finite
#print axioms ATK.ReflectedZeroFieldLocal.negative_budget_finite

#print axioms ATK.ReflectedZeroFieldLocal.pair_positive_right
#print axioms ATK.ReflectedZeroFieldLocal.negative_budget_zero_right
#print axioms ATK.ReflectedZeroFieldLocal.negative_budget_half_window

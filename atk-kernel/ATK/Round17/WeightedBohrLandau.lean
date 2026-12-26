import ATK.Round17.WeightedJensen
import ATK.Round17.RvMAllHeights
open Complex Set MeasureTheory Filter Metric Topology
open scoped Real
namespace ATK.Round17
open ATK.BohrLandau ATK.BLJensen ATK.BLMediaZeta ATK.ZetaSimetria ATK.BLProva
noncomputable def weight (ρ : ℂ) : ℝ := analyticOrderNatAt riemannZeta ρ
noncomputable def weightedTotal (T : ℝ) : ℝ := ∑ ρ ∈ (todos_finite T).toFinset, weight ρ
noncomputable def weightedRight (σ T : ℝ) : ℝ := ∑ ρ ∈ ((todos_finite T).subset (direita_subset σ T)).toFinset, weight ρ
theorem weighted_bohrLandau_pequeno {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → weightedRight (1 / 2 + δ) T ≤ C * T := by
  obtain ⟨M, hM0, hM⟩ := media_zeta (σ0 := 1 / 2 + δ / 2) (by linarith) (by linarith)
  have hr0 : 0 < 3 / 2 - 3 * δ / 4 := by linarith
  have hlam0 : 0 < Real.log ((3 / 2 - δ / 2) / (3 / 2 - 3 * δ / 4)) :=
    Real.log_pos ((one_lt_div hr0).mpr (by linarith))
  set lam : ℝ := Real.log ((3 / 2 - δ / 2) / (3 / 2 - 3 * δ / 4)) with hlam
  have hL00 : 0 ≤ -Real.log (2 - Real.pi ^ 2 / 6) := by
    have := Real.log_nonpos dois_menos_pos.le dois_menos_le_one
    linarith
  set L0 : ℝ := -Real.log (2 - Real.pi ^ 2 / 6) with hL0
  have hN30 : (0 : ℝ) ≤ weightedTotal 3 := by unfold weightedTotal; exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨weightedTotal 3 + (5 * M / 2 + L0) / (lam * δ), fun T hT => ?_⟩
  set A : Finset ℂ :=
    (todos_finite T).toFinset.filter (fun ρ => 1 / 2 + δ < ρ.re ∧ 3 ≤ ρ.im) with hA
  -- decomposição: alturas `≤ 3` e `≥ 3`
  have hdec : weightedRight (1 / 2 + δ) T ≤ weightedTotal 3 + (∑ ρ ∈ A, weight ρ) := by
    have hsub : direita (1 / 2 + δ) T ⊆ todos 3 ∪ (A : Set ℂ) := by
      rintro ρ ⟨hz, hre, him0, himT⟩
      by_cases h3 : ρ.im ≤ 3
      · exact Or.inl ⟨hz, him0, h3⟩
      · right
        rw [Finset.mem_coe, hA, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨⟨hz, him0, himT⟩, hre, by linarith⟩
    unfold weightedRight weightedTotal
    set B := (todos_finite 3).toFinset
    have hs : ((todos_finite T).subset (direita_subset (1/2 + δ) T)).toFinset ⊆ B ∪ A := by
      intro u hu
      have hu' : u ∈ direita (1/2 + δ) T := by simpa only [Set.Finite.mem_toFinset] using hu
      have hm := hsub hu'
      rcases hm with hm | hm
      · exact Finset.mem_union_left _ (by simpa only [Set.Finite.mem_toFinset, B] using hm)
      · exact Finset.mem_union_right _ hm
    calc _ ≤ ∑ u ∈ B ∪ A, weight u :=
          Finset.sum_le_sum_of_subset_of_nonneg hs (fun u _ _ => by unfold weight; positivity)
      _ ≤ (∑ u ∈ B, weight u) + ∑ u ∈ A, weight u := by
        have he := Finset.sum_union_inter (s₁ := B) (s₂ := A) (f := weight)
        have hn : 0 ≤ ∑ u ∈ B ∩ A, weight u := by exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith
  -- cada zero de altura `≥ 3` contribui com `δ`
  have hφint : ∀ ρ : ℂ, Integrable
      (Set.indicator (Icc (ρ.im - δ / 2) (ρ.im + δ / 2)) (fun _ => weight ρ))
      (volume.restrict (Icc 2 (T + 1))) := fun ρ =>
    (continuous_const.integrableOn_Icc).indicator measurableSet_Icc
  have hφval : ∀ ρ ∈ A, ∫ y in Icc 2 (T + 1),
      Set.indicator (Icc (ρ.im - δ / 2) (ρ.im + δ / 2)) (fun _ => weight ρ) y = weight ρ * δ := by
    intro ρ hρ
    rw [hA, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
    obtain ⟨⟨-, -, hle⟩, -, h3⟩ := hρ
    have hsub : Icc (ρ.im - δ / 2) (ρ.im + δ / 2) ⊆ Icc 2 (T + 1) :=
      Icc_subset_Icc (by linarith) (by linarith)
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
      measureReal_restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hgint : Integrable (fun y => ∑ ρ ∈ A,
      Set.indicator (Icc (ρ.im - δ / 2) (ρ.im + δ / 2)) (fun _ => weight ρ) y)
      (volume.restrict (Icc 2 (T + 1))) :=
    integrable_finset_sum A fun ρ _ => hφint ρ
  have hgval : ∫ y in Icc 2 (T + 1), ∑ ρ ∈ A,
      Set.indicator (Icc (ρ.im - δ / 2) (ρ.im + δ / 2)) (fun _ => weight ρ) y = (∑ ρ ∈ A, weight ρ) * δ := by
    rw [integral_finset_sum A fun ρ _ => hφint ρ, Finset.sum_congr rfl hφval,
      ← Finset.sum_mul]
  -- Jensen em cada altura
  obtain ⟨hFint, hFbound⟩ := fubini_media hδ hδ1 hM hT
  have hpt : ∀ y ∈ Icc 2 (T + 1), (∑ ρ ∈ A,
      Set.indicator (Icc (ρ.im - δ / 2) (ρ.im + δ / 2)) (fun _ => weight ρ) y) * lam ≤
      (2 * Real.pi)⁻¹ * (∫ θ in Ioc 0 (2 * Real.pi), H (3 / 2 - δ / 2) y θ) + L0 := by
    intro y hy
    set Sy : Finset ℂ := A.filter (fun ρ => y ∈ Icc (ρ.im - δ / 2) (ρ.im + δ / 2)) with hSy
    have hgy : (∑ ρ ∈ A, Set.indicator (Icc (ρ.im - δ / 2) (ρ.im + δ / 2))
        (fun _ => weight ρ) y) = ∑ ρ ∈ Sy, weight ρ := by
      conv_rhs => rw [hSy, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases hm : y ∈ Icc (ρ.im - δ / 2) (ρ.im + δ / 2)
      · simp [hm]
      · simp [hm]
    have hJ := weighted_jensen_y hδ hδ1 hy.1 (S := (Sy : Set ℂ)) Sy.finite_toSet (by
      intro ρ hρ
      rw [Finset.mem_coe, hSy, Finset.mem_filter] at hρ
      obtain ⟨hρA, hy1, hy2⟩ := hρ
      rw [hA, Finset.mem_filter, Set.Finite.mem_toFinset] at hρA
      obtain ⟨⟨⟨hz, -, h1⟩, -, -⟩, hre, -⟩ := hρA
      exact ⟨hz, hre, h1, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    rw [cA_eq] at hJ
    have heq : (Sy.finite_toSet.toFinset) = Sy := by ext x; simp
    rw [heq] at hJ
    change (∑ ρ ∈ Sy, weight ρ) * _ ≤ _ at hJ
    rw [hgy]
    linarith
  have hFL : IntegrableOn (fun y => (2 * Real.pi)⁻¹ *
      (∫ θ in Ioc 0 (2 * Real.pi), H (3 / 2 - δ / 2) y θ) + L0) (Icc 2 (T + 1)) :=
    hFint.add (continuous_const.integrableOn_Icc)
  have hmono := setIntegral_mono_on (hgint.mul_const lam) hFL measurableSet_Icc hpt
  rw [integral_mul_const, hgval, integral_add hFint (continuous_const.integrableOn_Icc),
    setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hmono
  -- aritmética final
  have hpos : 0 < lam * δ := mul_pos hlam0 hδ
  have h1 : ((∑ ρ ∈ A, weight ρ) : ℝ) * (lam * δ) ≤ (5 * M / 2 + L0) * T := by nlinarith
  have hcard : ((∑ ρ ∈ A, weight ρ) : ℝ) ≤ (5 * M / 2 + L0) / (lam * δ) * T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  have hN3T : weightedTotal 3 ≤ weightedTotal 3 * T := by nlinarith
  nlinarith


theorem weighted_bohrLandau (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → weightedRight (1 / 2 + δ) T ≤ C * T := by
  by_cases h : δ ≤ 1/4
  · exact weighted_bohrLandau_pequeno hδ h
  · obtain ⟨C, hC⟩ := weighted_bohrLandau_pequeno (δ := 1/4) (by norm_num) le_rfl
    refine ⟨C, fun T hT => le_trans ?_ (hC T hT)⟩
    unfold weightedRight
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ρ hρ
      simp only [Set.Finite.mem_toFinset] at hρ ⊢
      obtain ⟨hz, hre, h0, h1⟩ := hρ
      exact ⟨hz, by linarith, h0, h1⟩
    · exact fun ρ _ _ => Nat.cast_nonneg _

/-- Actual multiplicity-weighted right tail has asymptotic density zero. -/
theorem weighted_right_density (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun T : ℝ => weightedRight (1/2 + δ) T / (ATK.FechamentoO1.N T : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := weighted_bohrLandau δ hδ
  have hlim : Tendsto (fun T : ℝ => |C| / ((ATK.FechamentoO1.N T : ℝ) / T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop weighted_count_growth
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with T
    apply div_nonneg
    · unfold weightedRight
      exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    · positivity
  · filter_upwards [eventually_ge_atTop (2 : ℝ), weighted_count_growth.eventually_ge_atTop (1 : ℝ)] with T hT hN
    have hT0 : 0 < T := by linarith
    have hN0 : 0 < (ATK.FechamentoO1.N T : ℝ) := by
      linarith [(one_le_div hT0).mp hN]
    have hu := (hC T hT).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hT0.le)
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right hu hN0.le

end ATK.Round17
#print axioms ATK.Round17.weighted_bohrLandau_pequeno
#print axioms ATK.Round17.weighted_bohrLandau
#print axioms ATK.Round17.weighted_right_density

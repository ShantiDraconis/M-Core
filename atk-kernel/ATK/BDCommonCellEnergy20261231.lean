import ATK.GramSchur

/-! The reciprocal cells at common multiples of all generator indices carry
an unavoidable residual. Integrate a pointwise completed-square identity over
a measurable union of those genuine cells and use the disjoint tail energy
once, not separately for each cell. No positive limiting floor is assumed. -/

open MeasureTheory Set Filter
open ATK.Conditional.Riemann ATK.BaezDuarteBridge ATK.GramSchur

namespace ATK.BDCommonCellEnergy

theorem pointwise_budget (m s f : ℝ) (hm : 0 ≤ m) (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    m ≤ (1 + m) * (m * (1 - s*f)^2 + s^2) := by
  have hff : 0 ≤ 1-f^2 := by nlinarith [mul_nonneg hf (sub_nonneg.mpr hf1)]
  have hbase : m ≤ (1 + m*f^2) * (m*(1-s*f)^2+s^2) := by
    nlinarith [sq_nonneg ((1 + m*f^2)*s - m*f)]
  have hnon : 0 ≤ m*(1-s*f)^2+s^2 := by positivity
  have hfac : 1+m*f^2 ≤ 1+m := by nlinarith [mul_nonneg hm hff]
  exact hbase.trans (mul_le_mul_of_nonneg_right hfac hnon)

/-- Any measurable collection of actual common-multiple cells yields the
simultaneous lower bound m/(1+m), using its entire mass m. -/
theorem union_floor {N : ℕ} (c : Fin N → ℝ)
    (U : Set ℝ) (hU : MeasurableSet U) (hsub : U ⊆ Ioc (0:ℝ) 1)
    (hcell : ∀ t ∈ U, ∃ L : ℕ, 1 ≤ L ∧ (∀ k : Fin N, k.val + 1 ∣ L) ∧
      t ∈ ATK.OmegaGramL2.step L) :
    (volume.real U) / (1 + volume.real U) ≤ residualSq N c := by
  let m := volume.real U
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hfin : volume U ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hsub)
  by_cases hz : m=0
  · change m / (1+m) ≤ _
    rw [hz,zero_div]
    exact (DN_nonneg N).trans (ATK.RiemannConcrete.DN_le_residualSq N c)
  have hmp : 0 < m := lt_of_le_of_ne hm (Ne.symm hz)
  let s := tailS c
  have hpt : ∀ t ∈ U, 1/(1+m)-s^2/m ≤ res c t ^ 2 := by
    intro t ht
    obtain ⟨L,hL,hd,htL⟩ := hcell t ht
    rw [commonMultiple_cell_residual c hL hd htL]
    change 1/(1+m)-s^2/m ≤ (1-s*Int.fract (1/t))^2
    have hh := pointwise_budget m s (Int.fract (1/t)) hm (Int.fract_nonneg _) (Int.fract_lt_one _).le
    have hden : 0 < 1+m := by linarith
    have h2 : m/(1+m) ≤ m*(1-s*Int.fract (1/t))^2+s^2 :=
      (div_le_iff₀ hden).mpr (by nlinarith only [hh])
    have he : (1/(1+m)-s^2/m)*m = m/(1+m)-s^2 := by
      field_simp
    apply (le_of_mul_le_mul_right ?_ hmp)
    rw [he]
    nlinarith only [h2]
  have hi : IntegrableOn (fun t => res c t ^ 2) U :=
    (integrable_res_sq c).mono_set (hsub.trans Ioc_subset_Ioi_self)
  have hc : IntegrableOn (fun _ : ℝ => 1/(1+m)-s^2/m) U :=
    integrableOn_const hfin
  have hInt := setIntegral_mono_on hc hi hU hpt
  rw [setIntegral_const, smul_eq_mul] at hInt
  change m*(1/(1+m)-s^2/m) ≤ _ at hInt
  have heq : m*(1/(1+m)-s^2/m) = m/(1+m)-s^2 := by
    field_simp
  rw [heq] at hInt
  have hhead := setIntegral_mono_set ((integrable_res_sq c).mono_set Ioc_subset_Ioi_self)
    (Eventually.of_forall fun t => sq_nonneg (res c t)) hsub.eventuallyLE
  rw [residualSq_head_tail_exact]
  change m/(1+m) ≤ _ + s^2
  linarith

end ATK.BDCommonCellEnergy

namespace ATK.BDCommonCellEnergy

/-- All positive reciprocal cells of the period L; infinitely many
disjoint pieces of the concrete residual are retained. -/
noncomputable def periodCells (L : ℕ) : Set ℝ := ⋃ j : ℕ, ATK.OmegaGramL2.step ((j+1)*L)

theorem periodCells_measurable (L : ℕ) : MeasurableSet (periodCells L) := by
  unfold periodCells
  exact MeasurableSet.iUnion fun _ => measurableSet_Ioc

theorem periodCells_subset (L : ℕ) (hL : 1 ≤ L) : periodCells L ⊆ Ioc (0:ℝ) 1 := by
  intro t ht
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ht
  exact ATK.OmegaGramL2.step_subset _ (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hj

theorem period_floor_residual {N L : ℕ} (c : Fin N → ℝ)
    (hL : 1 ≤ L) (hd : ∀ k : Fin N, k.val+1 ∣ L) :
    volume.real (periodCells L) / (1 + volume.real (periodCells L)) ≤ residualSq N c := by
  apply union_floor c (periodCells L) (periodCells_measurable L) (periodCells_subset L hL)
  intro t ht
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ht
  refine ⟨(j+1)*L, ?_, ?_, hj⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · intro k
    exact (hd k).trans (dvd_mul_left L (j+1))

theorem period_floor_DN {N L : ℕ} (hL : 1 ≤ L) (hd : ∀ k : Fin N, k.val+1 ∣ L) :
    volume.real (periodCells L) / (1+volume.real (periodCells L)) ≤ DN N := by
  rw [ATK.GramBaezDuarte.DN_attained]
  exact period_floor_residual _ hL hd

theorem period_floor_LCM (N : ℕ) :
    volume.real (periodCells (generatorLCM N)) /
    (1+volume.real (periodCells (generatorLCM N))) ≤ DN N :=
  period_floor_DN (generatorLCM_pos N) dvd_generatorLCM

#print axioms pointwise_budget
#print axioms union_floor
#print axioms periodCells_measurable
#print axioms periodCells_subset
#print axioms period_floor_residual
#print axioms period_floor_DN
#print axioms period_floor_LCM

end ATK.BDCommonCellEnergy

namespace ATK.BDCommonCellEnergy

theorem step_measure (L : ℕ) (hL : 1 ≤ L) :
    volume.real (ATK.OmegaGramL2.step L) = cellMass L := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have hle := (one_div_lt_one_div_of_lt hp (show (L:ℝ) < (L:ℝ)+1 by linarith)).le
  unfold ATK.OmegaGramL2.step cellMass Measure.real
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

theorem first_cell_subset_period (L : ℕ) : ATK.OmegaGramL2.step L ⊆ periodCells L := by
  intro t ht
  apply Set.mem_iUnion.mpr
  refine ⟨0, ?_⟩
  simpa using ht

theorem periodMass_ge_cellMass (L : ℕ) (hL : 1 ≤ L) :
    cellMass L ≤ volume.real (periodCells L) := by
  rw [← step_measure L hL]
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top (by simp) (measure_mono (periodCells_subset L hL))
  · exact measure_mono (first_cell_subset_period L)

/-- This is strictly stronger than the prior rational common-multiple floor:
it includes every cell and no duplicate tail energy. -/
theorem period_floor_strictly_improves (L : ℕ) (hL : 1 ≤ L) :
    cellMass L / (2*(1+cellMass L)) <
      volume.real (periodCells L) / (1+volume.real (periodCells L)) := by
  have hc := cellMass_pos hL
  have hm := periodMass_ge_cellMass L hL
  have hp : 0 < volume.real (periodCells L) := hc.trans_le hm
  have hfirst : cellMass L / (2*(1+cellMass L)) < cellMass L/(1+cellMass L) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_pos hc (show 0 < 1+cellMass L by linarith)]
  refine hfirst.trans_le ?_
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hm]

#print axioms step_measure
#print axioms first_cell_subset_period
#print axioms periodMass_ge_cellMass
#print axioms period_floor_strictly_improves

end ATK.BDCommonCellEnergy

namespace ATK.BDCommonCellEnergy

theorem periodCells_pairwise (L : ℕ) (hL : 1 ≤ L) :
    Pairwise (fun i j : ℕ => Disjoint (ATK.OmegaGramL2.step ((i+1)*L))
      (ATK.OmegaGramL2.step ((j+1)*L))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t hi hj
  have hp (k : ℕ) : 1 ≤ (k+1)*L :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h1 := ATK.OmegaGramL2.floor_inv_of_mem_step _ (hp i) hi
  have h2 := ATK.OmegaGramL2.floor_inv_of_mem_step _ (hp j) hj
  rw [h1] at h2
  exact hij (by
    have he := Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) h2
    omega)

/-- No truncation of the countably many cell masses. -/
theorem periodMass_exact_series (L : ℕ) (hL : 1 ≤ L) :
    volume.real (periodCells L) = ∑' j : ℕ, cellMass ((j+1)*L) := by
  unfold Measure.real periodCells
  rw [measure_iUnion (periodCells_pairwise L hL) (fun _ => measurableSet_Ioc),
    ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro j
    exact step_measure _ (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
  · intro j
    exact ne_top_of_le_ne_top (by simp) (measure_mono
      (ATK.OmegaGramL2.step_subset _ (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))))

#print axioms periodCells_pairwise
#print axioms periodMass_exact_series

end ATK.BDCommonCellEnergy

namespace ATK.BDCommonCellEnergy

/-- The two missing exact moments of the full cell collection. -/
noncomputable def cellMoment (U : Set ℝ) (p : ℕ) : ℝ :=
  ∫ t in U, (Int.fract (1/t))^p

theorem cellMoment_two_nonneg (U : Set ℝ) : 0 ≤ cellMoment U 2 :=
  integral_nonneg fun t => sq_nonneg _

theorem cellMoment_integrable (U : Set ℝ) (hf : volume U ≠ ⊤) (p : ℕ) :
    IntegrableOn (fun t : ℝ => (Int.fract (1/t))^p) U := by
  apply Measure.integrableOn_of_bounded (M := 1) hf
  · exact ((measurable_const.div measurable_id).fract.pow_const p).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Int.fract_nonneg _) _)]
    exact pow_le_one₀ (Int.fract_nonneg _) (Int.fract_lt_one _).le

/-- Exact partial energy of all common-multiple cells and the entire tail.
The optimising scalar s is not claimed to be attainable by the full
Báez–Duarte residual; remaining cells are deliberately not discarded. -/
theorem exact_partial_energy {N : ℕ} (c : Fin N → ℝ)
    (U : Set ℝ) (hU : MeasurableSet U) (hsub : U ⊆ Ioc (0:ℝ) 1)
    (hcell : ∀ t ∈ U, ∃ L : ℕ, 1 ≤ L ∧ (∀ k : Fin N, k.val + 1 ∣ L) ∧
      t ∈ ATK.OmegaGramL2.step L) :
    (∫ t in U, res c t ^ 2) + tailS c ^ 2 =
      volume.real U - 2 * cellMoment U 1 * tailS c +
        (1+cellMoment U 2)*tailS c^2 := by
  let s := tailS c
  have hfin : volume U ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hsub)
  have h0 : IntegrableOn (fun _ : ℝ => (1:ℝ)) U := integrableOn_const hfin
  have h1 := (cellMoment_integrable U hfin 1).const_mul (2*s)
  have h2 := (cellMoment_integrable U hfin 2).const_mul (s^2)
  have hu : (∫ t in U, res c t^2) =
      ∫ t in U, ((1:ℝ) - 2*s*(Int.fract (1/t))^1) + s^2*(Int.fract (1/t))^2 := by
    apply setIntegral_congr_fun hU
    intro t ht
    obtain ⟨L,hL,hd,htL⟩ := hcell t ht
    change res c t ^ 2 = (1 - 2*s*(Int.fract (1/t))^1) + s^2*(Int.fract (1/t))^2
    rw [commonMultiple_cell_residual c hL hd htL]
    change (1-s*Int.fract (1/t))^2 = _
    ring
  have h01 : IntegrableOn (fun t : ℝ => (1:ℝ)-2*s*(Int.fract (1/t))^1) U := h0.sub h1
  rw [hu, integral_add h01 h2, integral_sub h0 h1,
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
  unfold cellMoment
  change volume.real U * 1 - (2*s)*(∫ t in U,(Int.fract (1/t))^1) +
     s^2*(∫ t in U,(Int.fract (1/t))^2) + s^2 = _
  ring

theorem exact_moment_floor {N : ℕ} (c : Fin N → ℝ)
    (U : Set ℝ) (hU : MeasurableSet U) (hsub : U ⊆ Ioc (0:ℝ) 1)
    (hcell : ∀ t ∈ U, ∃ L : ℕ, 1 ≤ L ∧ (∀ k : Fin N, k.val + 1 ∣ L) ∧
      t ∈ ATK.OmegaGramL2.step L) :
    volume.real U - cellMoment U 1 ^ 2 / (1 + cellMoment U 2) ≤ residualSq N c := by
  have hd : 0 < 1 + cellMoment U 2 := by linarith [cellMoment_two_nonneg U]
  have hcomplete : volume.real U - cellMoment U 1 ^ 2/(1+cellMoment U 2) ≤
      volume.real U - 2*cellMoment U 1*tailS c +
        (1+cellMoment U 2)*tailS c^2 := by
    have hh := sq_nonneg ((1+cellMoment U 2)*tailS c - cellMoment U 1)
    apply le_of_mul_le_mul_right _ hd
    have he : (volume.real U - cellMoment U 1 ^ 2/(1+cellMoment U 2))*(1+cellMoment U 2) =
        volume.real U*(1+cellMoment U 2)-cellMoment U 1^2 := by field_simp
    rw [he]
    nlinarith only [hh]
  rw [← exact_partial_energy c U hU hsub hcell] at hcomplete
  have hhead := setIntegral_mono_set ((integrable_res_sq c).mono_set Ioc_subset_Ioi_self)
    (Eventually.of_forall fun t => sq_nonneg (res c t)) hsub.eventuallyLE
  rw [residualSq_head_tail_exact]
  linarith

#print axioms cellMoment_two_nonneg
#print axioms cellMoment_integrable
#print axioms exact_partial_energy
#print axioms exact_moment_floor

end ATK.BDCommonCellEnergy

namespace ATK.BDCommonCellEnergy

/-- Exact-moment lower floor for the actual matrix minimizer. -/
theorem period_moment_floor_DN {N L : ℕ} (hL : 1 ≤ L) (hd : ∀ k : Fin N, k.val+1 ∣ L) :
    volume.real (periodCells L) - cellMoment (periodCells L) 1^2 /
      (1+cellMoment (periodCells L) 2) ≤ DN N := by
  rw [ATK.GramBaezDuarte.DN_attained]
  apply exact_moment_floor _ _ (periodCells_measurable L) (periodCells_subset L hL)
  intro t ht
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ht
  refine ⟨(j+1)*L, ?_, ?_, hj⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · intro k
    exact (hd k).trans (dvd_mul_left L (j+1))

/-- Feed the stronger genuine all-cell mass into the original compression
coefficient. This is an upper bound on finite compression, not a positive
lower bound on cumulative compression. -/
theorem exactCompression_le_periodFloor (N : ℕ) :
    ATK.RiemannConcrete.exactCompression N ≤
      1 - volume.real (periodCells (generatorLCM (N+1))) /
        (1+volume.real (periodCells (generatorLCM (N+1)))) := by
  have h := ATK.RiemannConcrete.exactCompression_step N
  have h1 := (ATK.RiemannConcrete.exactCompression_bounds N).2
  have h2 := ATK.RiemannConcrete.DN_le_one N
  have h3 := period_floor_LCM (N+1)
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h1)
  rw [mul_one, ← h] at h4
  linarith

theorem period_moment_floor_LCM (N : ℕ) :
    volume.real (periodCells (generatorLCM N)) - cellMoment (periodCells (generatorLCM N)) 1^2 /
      (1+cellMoment (periodCells (generatorLCM N)) 2) ≤ DN N :=
  period_moment_floor_DN (generatorLCM_pos N) dvd_generatorLCM

#print axioms period_moment_floor_DN
#print axioms exactCompression_le_periodFloor
#print axioms period_moment_floor_LCM

end ATK.BDCommonCellEnergy

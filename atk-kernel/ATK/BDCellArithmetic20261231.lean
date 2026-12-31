import ATK.BDCommonCellEnergy20261231

/-! Arithmetic reconstruction of the actual Báez–Duarte residual from its
reciprocal cells. The coefficient-independent target is retained; the
integer floors and slope are separate and all mixed terms remain exact. -/

open MeasureTheory Set Filter
open ATK.Conditional.Riemann ATK.BaezDuarteBridge ATK.GramSchur ATK.RiemannFaithful

namespace ATK.BDCellArithmetic

noncomputable def intercept {N : ℕ} (c : Fin N → ℝ) (k : ℕ) : ℝ :=
  1 + ∑ d : Fin N, c d * ((k / (d.val+1) : ℕ) : ℝ)

theorem residual_cell {N k : ℕ} (c : Fin N → ℝ) (hk : 0 < k)
    {t : ℝ} (ht : t ∈ ATK.OmegaGramL2.step k) :
    res c t = intercept c k - tailS c / t := by
  obtain ⟨ht0,hc⟩ := reciprocal_cell_coordinates k hk ht
  unfold res intercept tailS
  rw [chi_of_mem (ATK.OmegaGramL2.step_subset k hk ht)]
  have hterm (d : Fin N) :
      c d * rho (d.val+1) t =
        (c d / ((d.val:ℝ)+1))/t - c d * ((k/(d.val+1):ℕ):ℝ) := by
    rw [rho_cell_exact _ k (Nat.succ_pos _) ht0 hc, Nat.cast_succ]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

/-- Adjacent cells differ exactly by divisor incidences, not by an
approximation of the fractional part. -/
theorem intercept_jump {N : ℕ} (c : Fin N → ℝ) (k : ℕ) :
    intercept c (k+1) - intercept c k =
      ∑ d : Fin N, if d.val+1 ∣ k+1 then c d else 0 := by
  unfold intercept
  simp_rw [Nat.succ_div (a := k), Nat.cast_add, mul_add]
  rw [Finset.sum_add_distrib]
  have he : (∑ d : Fin N, c d * ↑(if d.val+1 ∣ k+1 then 1 else 0 : ℕ)) =
      ∑ d : Fin N, if d.val+1 ∣ k+1 then c d else 0 := by
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  rw [he]
  ring

theorem intercept_zero {N : ℕ} (c : Fin N → ℝ) : intercept c 0 = 1 := by
  simp [intercept]

/-- All cross terms in the exact L² cell energy. -/
theorem residual_cell_energy {N : ℕ} (c : Fin N → ℝ) (k : ℕ) (hk : 0 < k) :
    (∫ t in ATK.OmegaGramL2.step k, res c t ^ 2) =
      tailS c ^ 2 - 2 * intercept c k * tailS c * Real.log (((k:ℝ)+1)/(k:ℝ)) +
      intercept c k ^ 2 / ((k:ℝ)*((k:ℝ)+1)) := by
  let a : ℝ := 1/((k:ℝ)+1)
  let b : ℝ := 1/(k:ℝ)
  let A : ℝ := tailS c ^ 2
  let B : ℝ := 2 * intercept c k * tailS c
  let C : ℝ := intercept c k ^ 2
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a ≤ b := by dsimp [a,b]; exact one_div_le_one_div_of_le hk' (by linarith)
  have hzero : (0:ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun h => (not_le_of_gt ha) h.1
  have h1 : IntervalIntegrable (fun t : ℝ => t^(-2:ℝ)) volume a b :=
    ContinuousOn.intervalIntegrable (fun t ht => (Real.continuousAt_rpow_const t (-2) (Or.inl (fun h => hzero (h ▸ ht)))).continuousWithinAt)
  have h2 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ (fun t ht h => hzero (h ▸ ht)))
  have he : (∫ t in Ioc a b, res c t^2) =
    ∫ t in Ioc a b, A*t^(-2:ℝ)-B*t⁻¹+C := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    obtain ⟨ht0,_⟩ := reciprocal_cell_coordinates k hk ht
    change res c t ^ 2 = A*t^(-2:ℝ)-B*t⁻¹+C
    rw [residual_cell c hk ht, Real.rpow_neg ht0.le, Real.rpow_two]
    dsimp [A,B,C]
    ring
  change (∫ t in Ioc a b, res c t^2) = A-B*Real.log (((k:ℝ)+1)/(k:ℝ))+C/((k:ℝ)*((k:ℝ)+1))
  rw [he, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_add ((h1.const_mul A).sub (h2.const_mul B)) intervalIntegrable_const,
      intervalIntegral.integral_sub (h1.const_mul A) (h2.const_mul B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num,hzero⟩), integral_inv hzero, intervalIntegral.integral_const]
  have hpow : ((b ^ ((-2:ℝ)+1) - a ^ ((-2:ℝ)+1)) / ((-2:ℝ)+1)) = 1 := by
    norm_num
    rw [Real.rpow_neg_one,Real.rpow_neg_one]
    dsimp [a,b]; field_simp <;> ring
  rw [hpow, mul_one]
  have hrat : b/a = ((k:ℝ)+1)/(k:ℝ) := by dsimp [a,b]; field_simp
  rw [hrat]
  have hw : b-a = 1/((k:ℝ)*((k:ℝ)+1)) := by dsimp [a,b]; field_simp; ring
  rw [hw, smul_eq_mul]
  ring

theorem res_head_cells_exact {N : ℕ} (c : Fin N → ℝ) (M : ℕ) :
    (∫ t in Ioc (1/((M:ℝ)+1)) 1, res c t ^ 2) =
      ∑ k ∈ Finset.range M, ∫ t in Ioc (1/((k:ℝ)+2)) (1/((k:ℝ)+1)), res c t ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    let a : ℝ := 1/((M:ℝ)+2)
    let b : ℝ := 1/((M:ℝ)+1)
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have hab : a ≤ b := by dsimp [a,b]; apply one_div_le_one_div_of_le <;> linarith
    have hb1 : b ≤ 1 := by dsimp [b]; rw [div_le_iff₀ (by positivity)]; nlinarith
    have h := integrable_res_sq c
    have hu := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl : Disjoint (Ioc a b) (Ioc b 1))
      measurableSet_Ioc
      (h.mono_set (fun t ht => lt_trans ha ht.1))
      (h.mono_set (fun t ht => lt_trans hb ht.1))
    rw [Ioc_union_Ioc_eq_Ioc hab hb1] at hu
    rw [Finset.sum_range_succ, ← ih]
    push_cast
    rw [show (↑M : ℝ) + 1 + 1 = (↑M : ℝ) + 2 by ring]
    change (∫ t in Ioc a 1, res c t ^ 2) = (∫ t in Ioc b 1, res c t ^ 2) + ∫ t in Ioc a b, res c t ^ 2
    rw [hu, add_comm]

theorem res_infinite_tail_exact {N : ℕ} (c : Fin N → ℝ) (M : ℕ) :
    (∫ t in Ioc (0:ℝ) 1, res c t ^ 2) =
      (∑ k ∈ Finset.range M, ∫ t in Ioc (1/((k:ℝ)+2)) (1/((k:ℝ)+1)), res c t ^ 2) +
      (∫ t in Ioc (0:ℝ) (1/((M:ℝ)+1)), res c t ^ 2) := by
  let b : ℝ := 1/((M:ℝ)+1)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by dsimp [b]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have h := integrable_res_sq c
  have hu := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl : Disjoint (Ioc (0:ℝ) b) (Ioc b 1)) measurableSet_Ioc
    (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (fun t ht => lt_trans hb ht.1))
  rw [Ioc_union_Ioc_eq_Ioc hb.le hb1] at hu
  rw [hu, add_comm, res_head_cells_exact c M]


/-- Full finite arithmetic decomposition retains the true small-t tail.
    This gives an upper and lower bound without a truncated-zero error. -/
theorem residual_cut_exact {N : ℕ} (c : Fin N → ℝ) (M : ℕ) :
    residualSq N c =
      tailS c ^ 2 +
       (∑ j ∈ Finset.range M,
         (tailS c ^ 2 - 2 * intercept c (j+1) * tailS c *
          Real.log (((j:ℝ)+2)/((j:ℝ)+1)) +
          intercept c (j+1)^2 / (((j:ℝ)+1)*((j:ℝ)+2)))) +
        ∫ t in Ioc (0:ℝ) (1/((M:ℝ)+1)), res c t ^ 2 := by
  rw [residualSq_head_tail_exact, res_infinite_tail_exact c M]
  have hf : (∑ k ∈ Finset.range M, ∫ t in Ioc (1/((k:ℝ)+2)) (1/((k:ℝ)+1)), res c t ^ 2) =
      ∑ j ∈ Finset.range M,
         (tailS c ^ 2 - 2 * intercept c (j+1) * tailS c *
          Real.log (((j:ℝ)+2)/((j:ℝ)+1)) +
          intercept c (j+1)^2 / (((j:ℝ)+1)*((j:ℝ)+2))) := by
    apply Finset.sum_congr rfl
    intro j _
    have h := residual_cell_energy c (j+1) (Nat.succ_pos _)
    unfold ATK.OmegaGramL2.step at h
    push_cast at h
    rw [show (↑j:ℝ)+1+1 = (↑j:ℝ)+2 by ring] at h
    exact h
  rw [hf]
  ring


/-- Every actual intercept, including cells outside the common multiples,
has a coercive lower floor when combined with the genuine exterior tail.
This floor is positive at k≥2. -/
theorem intercept_floor {N : ℕ} (c : Fin N → ℝ) (k : ℕ) (hk : 2 ≤ k) :
    intercept c k ^ 2 * (1 / ((k:ℝ)*((k:ℝ)+1)) - 1/(2*(k:ℝ)^2)) ≤ residualSq N c := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkl : (2:ℝ) ≤ k := by exact_mod_cast hk
  let b := intercept c k
  let s := tailS c
  let l := Real.log (((k:ℝ)+1)/(k:ℝ))
  let m := 1 / ((k:ℝ)*((k:ℝ)+1))
  have hlog0 : 0 ≤ l := Real.log_nonneg (by apply (le_div_iff₀ hk0).2; linarith)
  have hlog : l ≤ 1/(k:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/(k:ℝ) by positivity)
    change Real.log (((k:ℝ)+1)/(k:ℝ)) ≤ 1/(k:ℝ)
    convert h using 1
    field_simp
    <;> ring
  have hl2 : l^2 ≤ (1/(k:ℝ))^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (add_nonneg hlog0 (show 0 ≤ 1/(k:ℝ) by positivity))]
  have hmul := mul_le_mul_of_nonneg_left hl2 (sq_nonneg b)
  have hcomplete : b^2*(m-1/(2*(k:ℝ)^2)) ≤ 2*s^2-2*b*s*l+b^2*m := by
    have he : 1/(2*(k:ℝ)^2) = (1/(k:ℝ))^2/2 := by field_simp <;> ring
    rw [he]
    nlinarith only [hmul, sq_nonneg (2*s-b*l)]
  have hhead := setIntegral_mono_set ((integrable_res_sq c).mono_set Ioc_subset_Ioi_self)
    (Eventually.of_forall fun t => sq_nonneg (res c t))
    (ATK.OmegaGramL2.step_subset k (show 1 ≤ k by omega)).eventuallyLE
  change (∫ t in ATK.OmegaGramL2.step k, res c t^2) ≤ _ at hhead
  rw [residual_cell_energy c k (by omega)] at hhead
  rw [residualSq_head_tail_exact]
  rw [show intercept c k ^2 / ((k:ℝ)*((k:ℝ)+1)) = b^2*m by dsimp [b,m]; ring] at hhead
  change s^2-2*b*s*l+b^2*m ≤ _ at hhead
  linarith only [hcomplete,hhead]


/-- The actual arithmetic intercepts on the first N cells determine
all N coefficients, without a matrix inversion or conjectural parameters. -/
theorem coefficients_unique {N : ℕ} (c d : Fin N → ℝ)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ N → intercept c k = intercept d k) : c = d := by
  funext i
  have hi : ∀ j : ℕ, ∀ hj : j < N, c ⟨j,hj⟩ = d ⟨j,hj⟩ := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hnext := h (j+1) (by omega) (by omega)
      have hprev : intercept c j = intercept d j := by
        by_cases hz : j = 0
        · simp [hz,intercept_zero]
        · exact h j (by omega) (by omega)
      have hsum := congrArg₂ (· - ·) hnext hprev
      rw [intercept_jump, intercept_jump] at hsum
      have hdif : (∑ a : Fin N, ((if a.val+1 ∣ j+1 then c a else 0) -
          (if a.val+1 ∣ j+1 then d a else 0))) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, sub_self]
      rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin N)] at hdif
      · simpa using sub_eq_zero.mp (by simpa using hdif : c ⟨j,hj⟩ - d ⟨j,hj⟩ = 0)
      · intro a _ hne
        by_cases hdiv : a.val+1 ∣ j+1
        · have hle := Nat.le_of_dvd (by omega : 0 < j+1) hdiv
          have hlt : a.val < j := by
            have ha : a.val ≠ j := fun e => hne (Fin.ext e)
            omega
          simp [hdiv, ih a.val hlt a.isLt]
        · simp [hdiv]
      · simp
  exact hi i.val i.isLt

#print axioms coefficients_unique
#print axioms intercept_floor
#print axioms res_head_cells_exact
#print axioms res_infinite_tail_exact
#print axioms residual_cut_exact
#print axioms residual_cell
#print axioms intercept_jump
#print axioms intercept_zero
#print axioms residual_cell_energy

end ATK.BDCellArithmetic

import ATK.OSTransferencia
import ATK.LigacaoNS

/-!
# The scalar contraction estimate on a dyadic grid below a finite horizon

The shared step is scalar, not an identification of the Yang–Mills Hilbert
space with Navier–Stokes. No PDE recurrence is inferred from the OS axioms.
-/

namespace ATK.NS_YM_Contraction

noncomputable def grid (T t : ℝ) (n : ℕ) : ℝ :=
  T - (T - t) / (2 : ℝ) ^ n

@[simp] theorem grid_zero (T t : ℝ) : grid T t 0 = t := by
  simp [grid]

theorem grid_mem {T t : ℝ} (ht : t ∈ Set.Ico 0 T) (n : ℕ) :
    grid T t n ∈ Set.Ico 0 T := by
  have hgap : 0 < T - t := sub_pos.mpr ht.2
  have hden : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hle : (T - t) / (2 : ℝ) ^ n ≤ T - t := div_le_self hgap.le hden
  have hpos : 0 < (T - t) / (2 : ℝ) ^ n := div_pos hgap (by positivity)
  have ht0 := ht.1
  change 0 ≤ T - (T - t) / (2 : ℝ) ^ n ∧ T - (T - t) / (2 : ℝ) ^ n < T
  constructor <;> linarith

/-- A polynomial upper bound at the time horizon becomes an exponential
    upper bound in the grid index; this meets the old OS scalar estimate. -/
theorem uniform_bound {T c K : ℝ} {d : ℕ} {y : ℝ → ℝ}
    (hc : 0 ≤ c) (hy : ∀ s ∈ Set.Ico 0 T, 0 ≤ y s)
    (hrec : ∀ t ∈ Set.Ico 0 T, ∀ n : ℕ, y (grid T t n) ^ 2 ≤ c * y (grid T t (n + 1)))
    (hcap : ∀ s ∈ Set.Ico 0 T, y s ^ 2 ≤ K / (T - s) ^ d) :
    ∀ t ∈ Set.Ico 0 T, y t ≤ c := by
  intro t ht
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have h := ATK.OSTransferencia.contracao_iter
    (a := fun n => y (grid T t n)) (M := K / (T - t) ^ d) (R := (2 : ℝ) ^ d)
    hc (fun n => hy _ (grid_mem ht n)) (hrec t ht) hR ?_
  · simpa using h
  · intro n
    have hgap : T - grid T t n = (T - t) / (2 : ℝ) ^ n := by simp [grid]
    calc
      y (grid T t n) ^ 2 ≤ K / (T - grid T t n) ^ d := hcap _ (grid_mem ht n)
      _ = (K / (T - t) ^ d) * ((2 : ℝ) ^ d) ^ n := by
        rw [hgap, div_pow, div_div_eq_mul_div]
        have hpow : ((2 : ℝ) ^ n) ^ d = ((2 : ℝ) ^ d) ^ n := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm n d]
        rw [hpow]
        ring

/-- In the actual NS model, the enstrophy is nonnegative. This does not
    identify its supremum with a solution's enstrophy; that is separate. -/
theorem enstrophy_nonnegative (u : ATK.LigacaoNS.modeloNS.Data) (t : ℝ) :
    0 ≤ ATK.LigacaoNS.modeloNS.enstrophy u t := by
  apply Real.sSup_nonneg
  rintro x ⟨_, U, _, _, _, rfl⟩
  apply MeasureTheory.integral_nonneg
  intro a
  unfold ATK.LigacaoNS.gradSq
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Conditional O3 reduction on the genuine model (no physical model replaced). -/
theorem nsO3_of_dyadic_hypotheses
    (h : ∀ u : ATK.LigacaoNS.modeloNS.Data, ATK.LigacaoNS.modeloNS.Admissible u →
      ∀ T : ℝ, 0 < T → ATK.LigacaoNS.modeloNS.SmoothOn u T →
        ∃ c K : ℝ, ∃ d : ℕ, 0 ≤ c ∧
          (∀ t ∈ Set.Ico 0 T, ∀ n : ℕ,
            (ATK.LigacaoNS.modeloNS.enstrophy u (grid T t n)) ^ 2 ≤
              c * ATK.LigacaoNS.modeloNS.enstrophy u (grid T t (n + 1))) ∧
          (∀ s ∈ Set.Ico 0 T,
            (ATK.LigacaoNS.modeloNS.enstrophy u s) ^ 2 ≤ K / (T - s) ^ d)) :
    ATK.Conditional.NavierStokes.EnstrophyAPrioriBoundQ ATK.LigacaoNS.modeloNS := by
  intro u hu T hT hS
  obtain ⟨c, K, d, hc, hrec, hcap⟩ := h u hu T hT hS
  exact (ATK.Conditional.NavierStokes.enstrophySup_finite_iff _ _ _).mpr
    ⟨c, uniform_bound hc (fun s _ => enstrophy_nonnegative u s) hrec hcap⟩

/-- A polynomial upper bound alone is consistent with blow-up. In particular it
    cannot be used as a substitute for the dyadic recurrence. -/
theorem cap_alone_allows_blowup :
    ∃ y : ℝ → ℝ,
      (∀ t ∈ Set.Ico 0 1, 0 ≤ y t ∧ y t ^ 2 ≤ 1 / (1 - t) ^ 2) ∧
      (∀ B : ℝ, ∃ t ∈ Set.Ico 0 1, B < y t) := by
  refine ⟨fun t => (1 - t)⁻¹, ?_, ?_⟩
  · intro t ht
    refine ⟨inv_nonneg.mpr (sub_nonneg.mpr ht.2.le), ?_⟩
    rw [inv_pow, one_div]
  · intro B
    let A : ℝ := max B 0 + 1
    have hA : 1 ≤ A := by
      dsimp [A]
      linarith [le_max_right B (0 : ℝ)]
    have hp : 0 < A := by linarith
    have hle : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
    have hi : 0 < A⁻¹ := inv_pos.mpr hp
    refine ⟨1 - A⁻¹, ⟨sub_nonneg.mpr hle, sub_lt_self _ hi⟩, ?_⟩
    change B < (1 - (1 - A⁻¹))⁻¹
    rw [sub_sub_cancel, inv_inv]
    dsimp [A]
    linarith [le_max_left B (0 : ℝ)]

end ATK.NS_YM_Contraction

#print axioms ATK.NS_YM_Contraction.grid_mem
#print axioms ATK.NS_YM_Contraction.uniform_bound
#print axioms ATK.NS_YM_Contraction.enstrophy_nonnegative
#print axioms ATK.NS_YM_Contraction.nsO3_of_dyadic_hypotheses
#print axioms ATK.NS_YM_Contraction.cap_alone_allows_blowup

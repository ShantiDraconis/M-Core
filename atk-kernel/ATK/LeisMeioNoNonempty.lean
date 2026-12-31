import ATK.LeisMeio20261230

open Real Complex Set
namespace ATK.LeisMeioNoNonempty
open ATK.LeisMeio ATK.ZetaSimetria

/-- Single non-unit theta scale suffices: universal scale equality is redundant. -/
theorem theta_two_forces_half {c : ℝ}
    (h : theta (1/2) = (2:ℝ)^c * theta 2) : c = 1/2 := by
  have hθ := theta_pos (t:=2) (by norm_num)
  have ha : 0 < (2:ℝ)^(1/2:ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hfe := theta_fe (t:=2) (by norm_num)
  rw [h] at hfe
  have e : (2:ℝ)^(1/2:ℝ) * theta 2 = (2:ℝ)^c * theta 2 := by
    conv_lhs => rw [hfe]
    rw [← mul_assoc,mul_one_div_cancel ha.ne',one_mul]
  have hpow := mul_right_cancel₀ hθ.ne' e
  have hl := congrArg Real.log hpow
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hl
  have hp : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  exact (mul_right_cancel₀ hp.ne' hl).symm

/-- Any one nonzero parameter fixes the weight, without a universal predicate. -/
theorem weight_one_sample_forces_half {c u : ℝ} (hu : u ≠ 0)
    (h : Real.exp (2*c*u) = Real.exp u) : c = 1/2 := by
  have he := Real.exp_injective h
  have he' : (2*c)*u=1*u := by linarith
  have hh := mul_right_cancel₀ hu he'
  linarith

/-- Explicitly padded projection. Original Z and its nonemptiness remain
    distinct; no claim of a genuine zero at the padding value. -/
noncomputable def ThetaPadded : ℝ := sSup (insert (1/2:ℝ) (Complex.re '' Z))

theorem padded_bdd : BddAbove (insert (1/2:ℝ) (Complex.re '' Z)) := by
  refine ⟨1,?_⟩
  rintro x hx
  rcases Set.mem_insert_iff.mp hx with h|h
  · rw [h]; norm_num
  · obtain ⟨s,hs,rfl⟩ := h
    exact hs.2.2.le

theorem padded_nonempty : (insert (1/2:ℝ) (Complex.re '' Z)).Nonempty :=
  ⟨1/2,Set.mem_insert _ _⟩

theorem padded_bounds : ThetaPadded ∈ Set.Icc (1/2:ℝ) 1 := by
  constructor
  · exact le_csSup padded_bdd (Set.mem_insert _ _)
  · apply csSup_le padded_nonempty
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hh|hh
    · rw [hh]; norm_num
    · obtain ⟨s,hs,rfl⟩ := hh
      exact hs.2.2.le

/-- Proof oriented to the actual original Riemann consumer, without
    requiring Z.Nonempty even in the degenerate empty case. -/
theorem rh_iff_padded_eq_half : RiemannHypothesis ↔ ThetaPadded = 1/2 := by
  constructor
  · intro h
    apply le_antisymm _ padded_bounds.1
    apply csSup_le padded_nonempty
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h0|h0
    · rw [h0]
    · obtain ⟨s,hs,rfl⟩ := h0
      rw [riemann_imp_re h hs]
  · intro h
    apply riemann_iff_torcao.mpr
    intro s hs
    have hle : s.re ≤ ThetaPadded := le_csSup padded_bdd
      (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hs))
    have hle' : (tensao s).re ≤ ThetaPadded := le_csSup padded_bdd
      (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (tensao_mem_Z hs)))
    rw [re_tensao,h] at hle'
    rw [h] at hle
    exact (torcao_fixo_iff s).mpr (by linarith)

theorem padded_eq_theta_of_nonempty (hne : Z.Nonempty) : ThetaPadded = Theta := by
  apply le_antisymm
  · apply csSup_le padded_nonempty
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hh|hh
    · rw [hh]
      exact half_le_Theta hne
    · exact le_csSup re_bdd hh
  · apply csSup_le (hne.image _)
    intro x hx
    exact le_csSup padded_bdd (Set.mem_insert_of_mem _ hx)

#print axioms theta_two_forces_half
#print axioms weight_one_sample_forces_half
#print axioms padded_bdd
#print axioms padded_nonempty
#print axioms padded_bounds
#print axioms rh_iff_padded_eq_half
#print axioms padded_eq_theta_of_nonempty
end ATK.LeisMeioNoNonempty

import ATK.Termos
namespace ATK.ExactStabilityMargin
theorem stable_margin : (1-(35/100:ℚ))*(1-71/100)-(4/100)*(3/100)=1873/10000 := by norm_num
theorem unstable_margin : (1-(35/100:ℚ))*(1-71/100)-(895/1000)*(87/100)= -(11803/20000) := by norm_num
theorem positive_weight_exists (a b c d : ℝ) (ha : a < 1) (hd : d < 1)
    (hc : 0 < c) (hb : 0 ≤ b) (hm : b*c < (1-a)*(1-d)) :
    ∃ w : ℝ, 0 < w ∧ a+w*c < 1 ∧ b+w*d < w := by
  have h : b/(1-d) < (1-a)/c := by
    apply (div_lt_div_iff₀ (sub_pos.mpr hd) hc).2
    exact hm
  let w := (b/(1-d)+(1-a)/c)/2
  have hl : b/(1-d) < w := by dsimp [w]; linarith
  have hu : w < (1-a)/c := by dsimp [w]; linarith
  have hn : 0 ≤ b/(1-d) := div_nonneg hb (sub_nonneg.mpr hd.le)
  refine ⟨w, lt_of_le_of_lt hn hl, ?_, ?_⟩
  have h1 := (lt_div_iff₀ hc).mp hu
  have h2 := (div_lt_iff₀ (sub_pos.mpr hd)).mp hl
  linarith
  linarith [(div_lt_iff₀ (sub_pos.mpr hd)).mp hl, mul_sub w 1 d, mul_one w]
theorem no_terminal_from_zero_alone : ¬ (∀ P : Prop, (0:ℝ)=0 → P) := by
  intro h
  exact h False rfl
#print axioms stable_margin
#print axioms unstable_margin
#print axioms positive_weight_exists
#print axioms no_terminal_from_zero_alone
end ATK.ExactStabilityMargin

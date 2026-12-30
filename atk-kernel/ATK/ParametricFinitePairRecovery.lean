import ATK.ParametricFinitePairExtraction
namespace ATK.ParametricFinitePairExtraction

/-- The possible first coordinates are exactly the roots of the
eliminant. This concerns only the independently specified 11-equation
auxiliary system, not any external conjecture. -/
theorem pair_fiber_nonempty_iff (x : ℂ) :
    (∃ w : ℂ, w ≠ 0 ∧ ∃ i j : Fin 11, i < j ∧
      relation i x w = 0 ∧ relation j x w = 0) ↔ eliminant x = 0 := by
  constructor
  · rintro ⟨w, _, i, j, hij, h1, h2⟩
    exact all_distinct_pairs i j hij x w h1 h2
  · intro h
    simp only [eliminant, mul_eq_zero] at h
    rcases h with (((((((h0 | h2) | h1) | hn1) | hh) | hnh) | hphi) | hpsi)
    · refine ⟨1, by norm_num, 0, 3, by decide, ?_, ?_⟩ <;> norm_num [relation, h0]
    · have hx : x = 2 := sub_eq_zero.mp h2
      refine ⟨1, by norm_num, 2, 3, by decide, ?_, ?_⟩ <;> norm_num [relation, hx]
    · have hx : x = 1 := sub_eq_zero.mp h1
      refine ⟨1, by norm_num, 1, 3, by decide, ?_, ?_⟩ <;> norm_num [relation, hx]
    · have hx : x = -1 := by linear_combination hn1
      refine ⟨-1, by norm_num, 4, 5, by decide, ?_, ?_⟩ <;> norm_num [relation, hx]
    · have hx : x = 1/2 := by linear_combination (1/2 : ℂ) * hh
      refine ⟨-1, by norm_num, 4, 9, by decide, ?_, ?_⟩ <;> norm_num [relation, hx]
    · have hx : x = -1/2 := by linear_combination (1/2 : ℂ) * hnh
      refine ⟨-1, by norm_num, 4, 7, by decide, ?_, ?_⟩ <;> norm_num [relation, hx]
    · have hx : x ≠ 0 := by
        intro hx
        rw [hx] at hphi
        norm_num at hphi
      refine ⟨x, hx, 6, 7, by decide, ?_, ?_⟩
      · simp [relation]
      · change x*x-x-1 = 0
        linear_combination hphi
    · have hx : x ≠ 0 := by
        intro hx
        rw [hx] at hpsi
        norm_num at hpsi
      refine ⟨x, hx, 6, 9, by decide, ?_, ?_⟩
      · simp [relation]
      · change -(x*x)+x-1 = 0
        linear_combination -hpsi

#print axioms pair_fiber_nonempty_iff
end ATK.ParametricFinitePairExtraction

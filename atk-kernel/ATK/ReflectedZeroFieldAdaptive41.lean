import ATK.ReflectedZeroFieldLocal

open Complex Filter Set
namespace ATK.ReflectedZeroFieldAdaptive41
open ATK.BaseRiemannXi ATK.ReflectedZeroField ATK.ReflectedZeroFieldXi
open ATK.ReflectedZeroFieldLocal
open ATK.ZeroClasses.Canonico ATK.ZeroClasses.CanonicoInteira ATK.ZeroClasses.LagariasHadamard

/-- Sharper exact window: a negative contribution must lie in the disk whose
radius is the horizontal displacement of the corresponding zero. -/
theorem negative_term_disk {s : ℂ} (hs : 1/2 < s.re) (hξ : riemannXi s ≠ 0)
    (q : ZM) (hn : fieldTerm s q < 0) :
    (s.re-1/2)^2+(s.im-(rZ q).im)^2 < ((rZ q).re-1/2)^2 := by
  obtain ⟨h₁,h₂⟩ := pair_denoms_nonzero hξ q
  exact (pair_negative_iff _ _ _ (by linarith) h₁ h₂).mp hn

/-- The adaptive height window shrinks as the observation point moves right. -/
theorem negative_term_height_sq {s : ℂ} (hs : 1/2 < s.re) (hξ : riemannXi s ≠ 0)
    (q : ZM) (hn : fieldTerm s q < 0) :
    (s.im-(rZ q).im)^2 < 1/4 - (s.re-1/2)^2 := by
  have hd := negative_term_disk hs hξ q hn
  obtain ⟨_,h0,h1⟩ := q.1.2
  have ha : |(rZ q).re-1/2| < 1/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  nlinarith [sq_abs ((rZ q).re-1/2), abs_nonneg ((rZ q).re-1/2)]

noncomputable def adaptiveWindow (s : ℂ) : Finset ZM :=
  (halfWindow s.im).filter fun q =>
    (s.re-1/2)^2+(s.im-(rZ q).im)^2 < ((rZ q).re-1/2)^2

/-- The adaptive finite support contains precisely the negative field terms;
    no zero on the critical line is a negative contributor. -/
theorem mem_adaptiveWindow_iff {s : ℂ} (hs : 1/2 < s.re) (hξ : riemannXi s ≠ 0)
    (q : ZM) : q ∈ adaptiveWindow s ↔ fieldTerm s q < 0 := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := pair_denoms_nonzero hξ q
    exact (pair_negative_iff _ _ _ (by linarith) h₁ h₂).mpr (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨?_, negative_term_disk hs hξ q h⟩
    apply Finset.mem_filter.mpr
    have hh := negative_term_local hs hξ q h
    exact ⟨mem_perto.mpr (le_trans hh.le (by norm_num)), hh⟩

/-- The original global negative budget is now evaluated only on exactly the
    contributing terms, not on the potentially larger half-window. -/
theorem adaptive_budget_exact {s : ℂ} (hs : 1/2 < s.re) (hξ : riemannXi s ≠ 0) :
    negativeBudget s = ∑ q ∈ adaptiveWindow s, -fieldTerm s q := by
  classical
  unfold negativeBudget
  calc
    _ = ∑ q ∈ adaptiveWindow s, (|fieldTerm s q|-fieldTerm s q)/2 := by
      apply tsum_eq_sum
      intro q hq
      have hn : 0 ≤ fieldTerm s q := by
        by_contra! hneg
        exact hq ((mem_adaptiveWindow_iff hs hξ q).mpr hneg)
      rw [abs_of_nonneg hn, sub_self, zero_div]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [abs_of_neg ((mem_adaptiveWindow_iff hs hξ q).mp hq)]
      ring

/-- Negative budget vanishes if and only if the exact adaptive set is empty. -/
theorem negative_budget_zero_iff_empty {s : ℂ} (hs : 1/2 < s.re) (hξ : riemannXi s ≠ 0) :
    negativeBudget s = 0 ↔ adaptiveWindow s = ∅ := by
  rw [adaptive_budget_exact hs hξ]
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < ∑ q ∈ adaptiveWindow s, -fieldTerm s q := by
      apply Finset.sum_pos
      · intro q hq
        exact neg_pos.mpr ((mem_adaptiveWindow_iff hs hξ q).mp hq)
      · exact Finset.nonempty_iff_ne_empty.mpr hne
    linarith
  · intro h
    rw [h, Finset.sum_empty]

end ATK.ReflectedZeroFieldAdaptive41

#print axioms ATK.ReflectedZeroFieldAdaptive41.negative_term_disk
#print axioms ATK.ReflectedZeroFieldAdaptive41.negative_term_height_sq
#print axioms ATK.ReflectedZeroFieldAdaptive41.mem_adaptiveWindow_iff
#print axioms ATK.ReflectedZeroFieldAdaptive41.adaptive_budget_exact
#print axioms ATK.ReflectedZeroFieldAdaptive41.negative_budget_zero_iff_empty

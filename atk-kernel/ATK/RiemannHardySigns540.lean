import ATK.RiemannMultiplicity540
open Complex Set
namespace ATK.RiemannHardySigns540
open ATK.ZetaSimetria ATK.RiemannMultiplicity540

/-- Exact correspondence to the external normalized gamma times zeta formula.
No choice of logarithmic phase and no assertion about an external numerical result. -/
theorem hardyZ_eq_normalized_gamma (t : ℝ) :
    hardyZ t = ((riemannZeta (1/2+t*I)*Gammaℝ (1/2+t*I)) /
      (‖Gammaℝ (1/2+t*I)‖ : ℂ)).re := by
  have hh := ofReal_hardyZ t
  have hn : (1/2 + (t:ℂ)*I : ℂ) ≠ 0 := by
    intro he; have h := congrArg Complex.re he; simp at h
  have hL : completedRiemannZeta (1/2+t*I) = riemannZeta (1/2+t*I)*Gammaℝ (1/2+t*I) := by
    rw [riemannZeta_def_of_ne_zero hn, div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by simp))]
  rw [hL] at hh
  exact congrArg Complex.re hh

/-- A strict Hardy sign change gives a genuine zero on the line inside the open interval.
This is the historical Turing detector's analytic statement with exact classical zeta. -/
theorem hardy_interval_root {l u : ℝ} (hlu : l ≤ u) (hs : hardyZ l * hardyZ u < 0) :
    ∃ z : ℂ, z ∈ Z ∧ z.re = 1/2 ∧ l < z.im ∧ z.im < u := by
  have hl : hardyZ l ≠ 0 := fun h => by rw [h,zero_mul] at hs; exact lt_irrefl 0 hs
  have hu : hardyZ u ≠ 0 := fun h => by rw [h,mul_zero] at hs; exact lt_irrefl 0 hs
  obtain ⟨t, ht, hz⟩ : ∃ t ∈ Icc l u, hardyZ t = 0 := by
    rcases mul_neg_iff.mp hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact intermediate_value_Icc' hlu continuous_hardyZ.continuousOn ⟨h2.le,h1.le⟩
    · exact intermediate_value_Icc hlu continuous_hardyZ.continuousOn ⟨h1.le,h2.le⟩
  have hlt : l<t := lt_of_le_of_ne ht.1 (fun e => hl (e ▸ hz))
  have htu : t<u := lt_of_le_of_ne ht.2 (fun e => hu (e ▸ hz))
  let z : ℂ := 1/2 + (t:ℂ)*I
  have hre : z.re = 1/2 := by simp [z]
  have him : z.im = t := by simp [z]
  exact ⟨z,⟨(hardyZ_eq_zero_iff t).mp hz,by rw [hre];norm_num,by rw [hre];norm_num⟩,hre,by rwa [him],by rwa [him]⟩

/-- At least n independently localized sign-change zeros exhaust a window when its exact
multiplicity count is at most n. In particular no hidden extra off-line zero remains. -/
theorem window_of_sign_changes {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (l u : Fin n → ℝ)
    (hlu : ∀ i, l i < u i) (hal : ∀ i, a ≤ l i) (hub : ∀ i, u i ≤ b)
    (hsep : ∀ i j, i < j → u i ≤ l j)
    (hs : ∀ i, hardyZ (l i)*hardyZ (u i) < 0)
    (hcount : windowMultiplicity a b ha ≤ n) :
    (∀ z ∈ window a b, z.re = 1/2) ∧ (window a b).ncard = n ∧
      windowMultiplicity a b ha = n ∧ ∀ z ∈ window a b, analyticOrderNatAt riemannZeta z = 1 := by
  classical
  have hex : ∀ i, ∃ z : ℂ, z ∈ Z ∧ z.re = 1/2 ∧ l i < z.im ∧ z.im < u i :=
    fun i => hardy_interval_root (hlu i).le (hs i)
  choose z hz using hex
  have hinj : Function.Injective z := by
    intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hp := (hz i).2.2.2.trans_le (hsep i j hij)
      rw [he] at hp
      exact (not_lt_of_ge (hz j).2.2.1.le) hp
    · have hp := (hz j).2.2.2.trans_le (hsep j i hji)
      rw [←he] at hp
      exact (not_lt_of_ge (hz i).2.2.1.le) hp
  have hsub : range z ⊆ window a b := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(hz i).1,(hal i).trans_lt (hz i).2.2.1,((hz i).2.2.2).le.trans (hub i)⟩
  have hnc : (window a b).ncard ≤ n := (ncard_le_multiplicity ha).trans hcount
  have he : (window a b).encard ≤ n := Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨window_finite ha,hnc⟩
  have hc : (range z).encard = n := by rw [hinj.encard_range]; simp
  have heq : range z = window a b := (finite_range _).eq_of_subset_of_encard_le hsub (by rw [hc];exact he)
  have hline : ∀ w ∈ window a b, w.re = 1/2 := by
    intro w hw; rw [←heq] at hw; obtain ⟨i,rfl⟩ := hw; exact (hz i).2.1
  have hcard : (window a b).ncard = n := by rw [←heq,Set.ncard_range_of_injective hinj];simp
  have hm : windowMultiplicity a b ha = n := le_antisymm hcount (hcard ▸ ncard_le_multiplicity ha)
  refine ⟨hline,hcard,hm,?_⟩
  intro w hw
  have hp : 0 < analyticOrderNatAt riemannZeta w := (zero_order_positive_finite hw.1).1
  by_contra hne
  have hgt : 1 < analyticOrderNatAt riemannZeta w := by omega
  have hlt : (∑ x ∈ (window_finite (b := b) ha).toFinset, (1:ℕ)) <
      ∑ x ∈ (window_finite (b := b) ha).toFinset, analyticOrderNatAt riemannZeta x := by
    apply Finset.sum_lt_sum
    · intro x hx
      have hx' : x ∈ window a b := by simpa using hx
      have hh := (zero_order_positive_finite hx'.1).1
      omega
    · exact ⟨w,by simpa using hw,hgt⟩
  rw [←Finset.card_eq_sum_ones,←Set.ncard_eq_toFinset_card _ (window_finite (b := b) ha)] at hlt
  change (window a b).ncard < windowMultiplicity a b ha at hlt
  rw [hcard,hm] at hlt
  exact (lt_irrefl n) hlt

end ATK.RiemannHardySigns540
#print axioms ATK.RiemannHardySigns540.hardyZ_eq_normalized_gamma
#print axioms ATK.RiemannHardySigns540.hardy_interval_root
#print axioms ATK.RiemannHardySigns540.window_of_sign_changes

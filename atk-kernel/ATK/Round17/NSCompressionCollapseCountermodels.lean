import ATK.Round17.CompressionBarrierExact
import Mathlib.Tactic.Linarith

/-!
Cross-project audit, original definitions and theorem quantifier scopes preserved.

Row 1781: mathematical schema of LRE_CompressionBarrier.lean, historical
blob 889c67151135e2febaf30fcaf25cb95cbe08e0ec.  Its universal claimed
conclusion is false, even when the same-fibre hypothesis is explicitly true.

Rows 1799,2433: semantic real interpretation of the approach hypothesis in
NS_collapse.lean, blob f2740aa2a5fa6b0109a792cae8e0581ac24c3dd7, with its
custom placeholder real type replaced by the standard real type for this
countermodel only.  No statement about actual Navier–Stokes solutions.
-/

namespace NavierStokes.LRE

/-- Residuals differing on one fibre exclude an exact factorization. This is
    what the original compressed obstruction argument does prove. -/
theorem residual_variation_excludes_exact_factorization {C D : Type}
    (pi : C → D) (R : C → ℝ)
    (h : ∃ x y : C, pi x = pi y ∧ R x ≠ R y) :
    ¬ ∃ F : D → ℝ, ∀ x : C, R x = F (pi x) := by
  rintro ⟨F, hF⟩
  obtain ⟨x, y, hpi, hR⟩ := h
  exact hR ((hF x).trans ((congrArg F hpi).trans (hF y).symm))

/-- Exact criterion for factorization: constancy on every nonempty fibre. -/
theorem exact_factorization_iff_constancy {C D : Type}
    (pi : C → D) (R : C → ℝ) :
    (∃ F : D → ℝ, ∀ x : C, R x = F (pi x)) ↔
      ∀ x y : C, pi x = pi y → R x = R y := by
  constructor
  · rintro ⟨F, hF⟩ x y hp
    exact (hF x).trans ((congrArg F hp).trans (hF y).symm)
  · intro h
    classical
    let F : D → ℝ := fun d => if hd : ∃ x : C, pi x = d then R (Classical.choose hd) else 0
    refine ⟨F, fun x => ?_⟩
    have hd : ∃ y : C, pi y = pi x := ⟨x, rfl⟩
    simp only [F, dif_pos hd]
    exact h x (Classical.choose hd) (Classical.choose_spec hd).symm

/-- Row1781 exact refuted consumer schema, from historical proof. -/
theorem row1781_consumer_refuted :
    ¬ (∀ {C D : Type} (pi : C → D) (R : C → ℝ) (F : D → ℝ),
       (∃ x y : C, pi x = pi y ∧ R x ≠ R y) → ¬ ControlsResidual pi R F) :=
  compression_barrier_refuted

end NavierStokes.LRE

namespace NSCollapseSemantic

noncomputable def counterI (t : ℝ) : ℝ := if t < 1 then max 0 t else 0

theorem counterI_in_range (t : ℝ) : 0 ≤ counterI t ∧ counterI t < 1 := by
  unfold counterI
  split
  · exact ⟨le_max_left _ _, max_lt (by norm_num) (by assumption)⟩
  · norm_num

theorem counterI_ne_one (t : ℝ) : counterI t ≠ 1 := ne_of_lt (counterI_in_range t).2

theorem counterI_approaches_one_before_one :
    ∀ ε > (0 : ℝ), ∃ t < 1, |counterI t - 1| < ε := by
  intro ε hε
  let d := min (ε / 2) ((1 : ℝ) / 2)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hdle : d ≤ (1 : ℝ) / 2 := min_le_right _ _
  have hdep : d ≤ ε / 2 := min_le_left _ _
  let t := 1 - d
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  refine ⟨t, ht1, ?_⟩
  rw [counterI, if_pos ht1, max_eq_right ht0]
  have he : t - 1 = -d := by dsimp [t]; linarith
  rw [he, abs_neg, abs_of_pos hd]
  linarith

/-- The real-valued semantic form of the collapse axiom allows a designated
    blow-up time despite pointwise avoidance of 1. -/
theorem row1799_countermodel :
    ∃ (I : ℝ → ℝ) (B : ℝ → Prop),
      (∀ t, 0 ≤ I t ∧ I t < 1) ∧
      (∀ T, B T → ∀ ε > (0 : ℝ), ∃ t < T, |I t - 1| < ε) ∧
      (∀ t, I t ≠ 1) ∧ (∃ T, B T) := by
  refine ⟨counterI, fun T => T = 1, counterI_in_range, ?_, counterI_ne_one, ⟨1, rfl⟩⟩
  intro T hT
  subst T
  exact counterI_approaches_one_before_one

theorem row2433_countermodel :
    ∃ (I : ℝ → ℝ) (B : ℝ → Prop),
      (∀ t, 0 ≤ I t ∧ I t < 1) ∧
      (∀ T, B T → ∀ ε > (0 : ℝ), ∃ t < T, |I t - 1| < ε) ∧
      (∀ t, 0 ≤ t → I t ≠ 1) ∧ (∃ T, B T) := by
  obtain ⟨I, B, hRange, hApproach, hAvoid, hB⟩ := row1799_countermodel
  exact ⟨I, B, hRange, hApproach, fun t _ => hAvoid t, hB⟩

/-- A genuine uniform gap, not pointwise inequality, suffices for the
    contrapositive of the approach hypothesis in the formal prototype. -/
theorem no_blowup_of_uniform_gap (I : ℝ → ℝ) (B : ℝ → Prop)
    (hApproach : ∀ T, B T → ∀ ε > (0 : ℝ), ∃ t < T, |I t - 1| < ε)
    (hGap : ∃ δ > (0 : ℝ), ∀ t, δ ≤ |I t - 1|) :
    ¬ ∃ T, B T := by
  rintro ⟨T, hT⟩
  obtain ⟨δ, hδ, hUniform⟩ := hGap
  obtain ⟨t, _, hlt⟩ := hApproach T hT δ hδ
  exact (not_lt_of_ge (hUniform t)) hlt

end NSCollapseSemantic

#print axioms NavierStokes.LRE.residual_variation_excludes_exact_factorization
#print axioms NavierStokes.LRE.exact_factorization_iff_constancy
#print axioms NavierStokes.LRE.row1781_consumer_refuted
#print axioms NSCollapseSemantic.counterI_in_range
#print axioms NSCollapseSemantic.counterI_ne_one
#print axioms NSCollapseSemantic.counterI_approaches_one_before_one
#print axioms NSCollapseSemantic.row1799_countermodel
#print axioms NSCollapseSemantic.row2433_countermodel
#print axioms NSCollapseSemantic.no_blowup_of_uniform_gap

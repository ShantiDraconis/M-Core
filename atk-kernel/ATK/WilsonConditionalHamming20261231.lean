import ATK.WilsonNeighborhoodBudget20261231

/-! Telescope actual normalized Wilson conditionals along finite,
one-site changes. This gives the comparison inequality for arbitrary
exterior assignments from the certified single-site envelope, and
uses the local support to count only the changed neighboring sites. -/
open MeasureTheory
open ATK.BaseWilsonMedida ATK.BaseRedeCalibre ATK.SpecialUnitaryWilsonProducer
namespace ATK.SpecialUnitaryWilsonProducer
variable {N : Type*} [Fintype N] [DecidableEq N]
attribute [local instance] suLocalMS suLocalBorel suLocalInv
  matrixLocalSecondCountable suLocalSecondCountable suLocalT2 suLocalTopGroup
variable {d L : ℕ} [NeZero L]

noncomputable def conditionalInfluenceCoeff (d : ℕ) (β : ℝ) : ℝ :=
  1-Real.exp (-(|β| *(6*(Fintype.card N:ℝ)*(d:ℝ)^2)))

theorem conditionalInfluenceCoeff_nonneg (d : ℕ) (β : ℝ) :
    0 ≤ conditionalInfluenceCoeff (N:=N) d β := by
  unfold conditionalInfluenceCoeff
  have h := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity : 0≤|β| *(6*(Fintype.card N:ℝ)*(d:ℝ)^2)))
  linarith

/-- For any finite change set D, agreement outside D only within the
actual source-neighborhood suffices. No assumption on distant U,V. -/
theorem actual_suWilson_hamming_comparison
    (s : Sitio d L) (β : ℝ) (A : Set (Fin d → SU N)) (hA : MeasurableSet A)
    (D : Finset (Sitio d L)) :
    ∀ U V : Elos d L (SU N),
    (∀ y ∈ siteNeighborhood s, y ≠ s → y ∉ D → ∀ k, U y k = V y k) →
      |(siteLaw suTrace U s β (suSiteHaar (N:=N) d)).real A -
       (siteLaw suTrace V s β (suSiteHaar (N:=N) d)).real A| ≤
       (D.card:ℝ)*conditionalInfluenceCoeff (N:=N) d β := by
  classical
  let P := fun U : Elos d L (SU N) => (siteLaw suTrace U s β (suSiteHaar (N:=N) d)).real A
  let C := conditionalInfluenceCoeff (N:=N) d β
  change ∀ U V, _ → |P U-P V| ≤ (D.card:ℝ)*C
  induction D using Finset.induction_on with
  | empty =>
      intro U V h
      have heq := actual_suWilson_conditional_locality U V s β
        (fun y hy hne k => h y hy hne (by simp) k)
      have hP : P U=P V := by unfold P; rw [heq]
      rw [hP]
      simp
  | @insert r D hr ih =>
      intro U V h
      let W := siteUpdate U r (V r)
      have hWV : ∀ y ∈ siteNeighborhood s, y ≠ s → y ∉ D →
          ∀ k, W y k=V y k := by
        intro y hy hne hyD k
        by_cases heq : y=r
        · simp [W,siteUpdate,heq]
        · have hyI : y∉insert r D := by simp [heq,hyD]
          simp only [W,siteUpdate,if_neg heq]
          exact h y hy hne hyI k
      have h₁ : |P U-P W| ≤ C :=
        actual_suWilson_conditional_influence U W s β A hA
      have h₂ := ih W V hWV
      calc
        |P U-P V| ≤ |P U-P W|+|P W-P V| := by
          rw [show P U-P V = (P U-P W)+(P W-P V) by ring]
          exact abs_add_le _ _
        _ ≤ C+(D.card:ℝ)*C := add_le_add h₁ h₂
        _ = ((insert r D).card:ℝ)*C := by
          rw [Finset.card_insert_of_notMem hr,Nat.cast_succ]
          ring

/-- Count the genuinely changed neighboring source sites, not the
volume, preserving the actual site coordinate set. -/
noncomputable def changedNeighborhood (s : Sitio d L) (U V : Elos d L (SU N)) :
    Finset (Sitio d L) := by
  classical
  exact (neighborhoodEnvelope s).filter (fun y => y ≠ s ∧ U y ≠ V y)

theorem actual_suWilson_changedNeighborhood_bound
    (s : Sitio d L) (β : ℝ) (A : Set (Fin d → SU N)) (hA : MeasurableSet A)
    (U V : Elos d L (SU N)) :
      |(siteLaw suTrace U s β (suSiteHaar (N:=N) d)).real A -
       (siteLaw suTrace V s β (suSiteHaar (N:=N) d)).real A| ≤
       ((changedNeighborhood s U V).card:ℝ)*conditionalInfluenceCoeff (N:=N) d β := by
  classical
  apply actual_suWilson_hamming_comparison s β A hA _ U V
  intro y hy hne hnot k
  have heq : U y=V y := by
    by_contra hh
    apply hnot
    unfold changedNeighborhood
    exact Finset.mem_filter.mpr ⟨site_mem_neighborhoodEnvelope s y hy,hne,hh⟩
  exact congrFun heq k

/-- The same arbitrary-exterior comparison becomes contractive in the
actual Hamming/count metric for each fixed finite-lattice specification
at the 4D strong-coupling threshold, independent of volume. -/
theorem actual_suWilson_changedNeighborhood_row_lt_one_4d
    (s : Sitio 4 L) (β : ℝ) (A : Set (Fin 4 → SU N)) (hA : MeasurableSet A)
    (U V : Elos 4 L (SU N))
    (hβ : 2400*(Fintype.card N:ℝ)*|β| < 1) :
    |(siteLaw suTrace U s β (suSiteHaar (N:=N) 4)).real A -
     (siteLaw suTrace V s β (suSiteHaar (N:=N) 4)).real A| < 1 := by
  refine (actual_suWilson_changedNeighborhood_bound s β A hA U V).trans_lt ?_
  have hc : ((changedNeighborhood s U V).card : ℝ) ≤ 25 := by
    have hn : (changedNeighborhood s U V).card ≤ 1+4+4+4*4 :=
      (Finset.card_filter_le _ _).trans (neighborhoodEnvelope_card s)
    exact_mod_cast hn
  have hC := conditionalInfluenceCoeff_nonneg (N:=N) 4 β
  apply (mul_le_mul_of_nonneg_right hc hC).trans_lt
  unfold conditionalInfluenceCoeff
  have hx := Real.add_one_le_exp (-(|β| *(6*(Fintype.card N:ℝ)*(4:ℝ)^2)))
  norm_num at hx ⊢
  linarith [show 25*(|β| *(6*(Fintype.card N:ℝ)*16)) =
    2400*(Fintype.card N:ℝ)*|β| by ring]

#print axioms conditionalInfluenceCoeff_nonneg
#print axioms actual_suWilson_hamming_comparison
#print axioms changedNeighborhood
#print axioms actual_suWilson_changedNeighborhood_bound
#print axioms actual_suWilson_changedNeighborhood_row_lt_one_4d
end ATK.SpecialUnitaryWilsonProducer

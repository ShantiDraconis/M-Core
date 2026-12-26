import ATK.HodgePointCycle

open AlgebraicGeometry ATK.HodgeOficial ATK.HodgeOfficialCycleLinear
open ATK.HodgePointCycle

namespace ATK.HodgePointConsumer

/-- The actual rational point-cycle on any scheme at a designated point. -/
noncomputable def pointCycle (V : VariedadeProjetivaLisa) (x : V.X) :
    AlgebraicCycle V.X ℚ := by
  classical
  exact Function.locallyFinsuppWithin.single x 1

theorem pointCycle_codim_zero (V : VariedadeProjetivaLisa) (x : V.X)
    (hx : ringKrullDim (V.X.presheaf.stalk x) = 0) :
    pointCycle V x ∈ CiclosCodim V.X 0 := by
  classical
  intro y hy
  have hxy : y = x := by
    by_contra! hn
    apply hy
    simp [pointCycle, hn]
  subst y
  exact hx

/-- In an actual singleton analytic space every degree-zero class is a
rational multiple of one generator. It suffices to certify one genuine
codimension-zero cycle with nonzero class; no surjectivity is assumed. -/
theorem codim_zero_from_nonzero_cycle {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) [Unique (C.an V)]
    (z : AlgebraicCycle V.X ℚ) (hz : z ∈ CiclosCodim V.X 0)
    (hcl : C.cl V 0 z ≠ 0) (α : H2p (C.an V) 0) :
    ∃ w ∈ CiclosCodim V.X 0, C.cl V 0 w = α := by
  obtain ⟨a,ha⟩ := H0generated (C.an V) α
  obtain ⟨b,hb⟩ := H0generated (C.an V) (C.cl V 0 z)
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_smul] at hb
    exact hcl hb.symm
  refine ⟨(a/b) • z, (ciclosCodimSubmodule V.X 0).smul_mem _ hz, ?_⟩
  rw [cl_rat_smul hC, ← hb, smul_smul, div_mul_cancel₀ _ hb0, ha]

/-- Actual official Hodge-model consumer for codimension zero once the
point-cycle normalization and the singleton analytic comparison are supplied. -/
theorem codim_zero_model_algebraic {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) [Unique (C.an V)] (x : V.X)
    (hx : ringKrullDim (V.X.presheaf.stalk x) = 0)
    (hcl : C.cl V 0 (pointCycle V x) ≠ 0)
    (α : H2p (C.an V) 0) :
    (modelo C).IsAlgebraic (X := V) (p := 0) α :=
  codim_zero_from_nonzero_cycle hC V (pointCycle V x) (pointCycle_codim_zero V x hx) hcl α

/-- Degree zero from the one nonzero cycle; positive degrees from the
independently-proved singular homology vanishing. The original Hodge consumer
is supplied for every degree of this variety, retaining only the actual
geometric point comparison and class normalization. -/
theorem singleton_variety_hodge_consumer {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) [Unique (C.an V)] (x : V.X)
    (hx : ringKrullDim (V.X.presheaf.stalk x) = 0)
    (hcl : C.cl V 0 (pointCycle V x) ≠ 0) :
    ∀ (p : ℕ) (α : H2p (C.an V) p),
      ATK.L3Base.IsHodgeClass (C.hodge V p) α →
      ∃ z ∈ CiclosCodim V.X p, C.cl V p z = α := by
  intro p α _
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact codim_zero_from_nonzero_cycle hC V (pointCycle V x)
      (pointCycle_codim_zero V x hx) hcl α
  · letI : TotallyDisconnectedSpace (C.an V) :=
      ⟨fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
    exact ATK.HodgeOfficialVanishing.positive_codim_algebraic_of_totallyDisconnected hC V p hp α

end ATK.HodgePointConsumer

#print axioms ATK.HodgePointConsumer.pointCycle_codim_zero
#print axioms ATK.HodgePointConsumer.codim_zero_from_nonzero_cycle
#print axioms ATK.HodgePointConsumer.codim_zero_model_algebraic
#print axioms ATK.HodgePointConsumer.singleton_variety_hodge_consumer

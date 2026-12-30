import ATK.ExactGlobalFrontierReducedFour
import ATK.BealPowerTwoResidual
import ATK.HodgePointConsumer

/-! Preserve all original terminal statements while removing another
unconditional primitive Beal family and all normalized singleton Hodge
cases. No new global geometry assumption beyond explicit Coerente C.
The singleton case is removed only when its actual nonzero cycle is known. -/
open AlgebraicGeometry ATK.HodgeOficial
namespace ATK.ExactGlobalFrontierOS
open ATK.Termos

def PointCovered (C : ConstrucoesHodge) (V : VariedadeProjetivaLisa) : Prop :=
  Nonempty (Unique (C.an V)) ∧ ∃ x : V.X,
    ringKrullDim (V.X.presheaf.stalk x) = 0 ∧
    C.cl V 0 (ATK.HodgePointConsumer.pointCycle V x) ≠ 0

def HodgeRemainingAfterPoint (C : ConstrucoesHodge) : Prop :=
  ∀ (V : VariedadeProjetivaLisa) (p : ℕ) (α : H2p (C.an V) p),
    α ≠ 0 → (p = 0 ∨ ¬ TotallyDisconnectedSpace (C.an V)) →
    ¬ PointCovered C V →
    ATK.L3Base.IsHodgeClass (C.hodge V p) α →
    ∃ z ∈ CiclosCodim V.X p, C.cl V p z = α

theorem hodgeRemainingAfterPoint_iff {C : ConstrucoesHodge} (hC : Coerente C) :
    HodgeRemainingAfterPoint C ↔ HodgeRemaining C := by
  classical
  constructor
  · intro h V p α hα hp hclass
    by_cases hc : PointCovered C V
    · obtain ⟨⟨u⟩, x, hx, hcl⟩ := hc
      letI := u
      exact ATK.HodgePointConsumer.singleton_variety_hodge_consumer hC V x hx hcl p α hclass
    · exact h V p α hα hp hc hclass
  · intro h V p α hα hp _ hclass
    exact h V p α hα hp hclass

structure ReducedSix (C : ConstrucoesHodge) : Prop where
  rh : RH.produtorQ
  beal : ATK.BealPowerTwoResidual.ExclusaoResidualPowerTwo
  ns : ATK.NSTerminalLocalDischarge.O3BeyondPicard
  pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  bsdLow : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdHigh : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdRefined : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  hodge : HodgeRemainingAfterPoint C
  ym : ATK.YMOS.YM_OS_OneHaar

theorem reducedSix_iff {C : ConstrucoesHodge} (hC : Coerente C) :
    ReducedSix C ↔ ReducedFour C := by
  constructor
  · intro h
    exact ⟨h.rh, ATK.BealPowerTwoResidual.even_known_iff_power_two.mpr h.beal,
      h.ns, h.pnp, h.bsdLow, h.bsdHigh, h.bsdRefined,
      (hodgeRemainingAfterPoint_iff hC).mp h.hodge, h.ym⟩
  · intro h
    exact ⟨h.rh, ATK.BealPowerTwoResidual.even_known_iff_power_two.mp h.beal,
      h.ns, h.pnp, h.bsdLow, h.bsdHigh, h.bsdRefined,
      (hodgeRemainingAfterPoint_iff hC).mpr h.hodge, h.ym⟩

def finalRootReducedSix {C : ConstrucoesHodge} (hC : Coerente C) (h : ReducedSix C) :
    MCore.Terminal.FINAL_ROOT_SETE_OS C :=
  finalRootReducedFour hC ((reducedSix_iff hC).mp h)

end ATK.ExactGlobalFrontierOS
#print axioms ATK.ExactGlobalFrontierOS.hodgeRemainingAfterPoint_iff
#print axioms ATK.ExactGlobalFrontierOS.reducedSix_iff
#print axioms ATK.ExactGlobalFrontierOS.finalRootReducedSix

import ATK.ExactGlobalFrontierReducedThree
import ATK.HodgeOfficialResidual

/-! Four exact residual reductions on the original chosen terminal statements.
Hodge requires an explicitly coherent cycle map. This is not a faithful
construction of C, which is still a separate geometric obligation. -/
open ATK.HodgeOficial
namespace ATK.ExactGlobalFrontierOS
open ATK.Termos

def HodgeRemaining (C : ConstrucoesHodge) : Prop :=
  ∀ (V : VariedadeProjetivaLisa) (p : ℕ) (α : H2p (C.an V) p),
    α ≠ 0 → (p = 0 ∨ ¬ TotallyDisconnectedSpace (C.an V)) →
    ATK.L3Base.IsHodgeClass (C.hodge V p) α →
    ∃ z ∈ CiclosCodim V.X p, C.cl V p z = α

structure ReducedFour (C : ConstrucoesHodge) : Prop where
  rh : RH.produtorQ
  beal : ATK.BealEvenFLTResidual.ExclusaoResidualEvenKnown
  ns : ATK.NSTerminalLocalDischarge.O3BeyondPicard
  pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  bsdLow : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdHigh : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdRefined : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  hodge : HodgeRemaining C
  ym : ATK.YMOS.YM_OS_OneHaar

/-- Coherence is not assumed without an explicit proof. -/
theorem reducedFour_iff {C : ConstrucoesHodge} (hC : Coerente C) : ReducedFour C ↔ Frontier C := by
  rw [← reducedThree_iff]
  constructor
  · intro h
    have hH : HodgeOficial C := (ATK.HodgeOfficialResidual.hodgeOficial_iff_nonzero_remaining hC).mpr h.hodge
    have hm := (hodgeOficial_iff_modelo C).mp hH
    obtain ⟨hk, ho⟩ := (Hodge.decomposicao (modelo C)).mp hm
    exact ⟨h.rh, h.beal, h.ns, h.pnp, h.bsdLow, h.bsdHigh, h.bsdRefined, hk, ho, h.ym⟩
  · intro h
    have hm := Hodge.fecha h.hodgeKnown h.hodgeMiddle
    have hH := (hodgeOficial_iff_modelo C).mpr hm
    exact ⟨h.rh, h.beal, h.ns, h.pnp, h.bsdLow, h.bsdHigh, h.bsdRefined,
      (ATK.HodgeOfficialResidual.hodgeOficial_iff_nonzero_remaining hC).mp hH, h.ym⟩

/-- Original seven positive witness types, from nine residual fields AND
explicit coherence of genuine Hodge constructions. -/
def finalRootReducedFour {C : ConstrucoesHodge} (hC : Coerente C) (h : ReducedFour C) :
    MCore.Terminal.FINAL_ROOT_SETE_OS C :=
  finalRootOS ((reducedFour_iff hC).mp h)

end ATK.ExactGlobalFrontierOS
#print axioms ATK.ExactGlobalFrontierOS.reducedFour_iff
#print axioms ATK.ExactGlobalFrontierOS.finalRootReducedFour

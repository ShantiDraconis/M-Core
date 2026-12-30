import ATK.ConsolidatedProof
import ATK.ClosedMathReal

/-!
# Proof graph over the actual fourteen theorem inputs

The statements are the types in ATK.ClosedMathReal.Lacunas. Hodge and
Yang–Mills are deliberately still indexed by their models. This does not
establish that any choice of those models is faithful. The initial layer
contains only the two kernel-derived terms imported here; the external RH
proof is kept explicit so that this module cannot recertify it by accident.
-/

namespace ATK.ConcreteProofGraph

open ATK.Termos ATK.ConsolidatedProof

inductive Endpoint
  | rh | beal | nsB3 | nsO3 | pnp | modularidade | mordellWeil
  | bsdB6 | bsdO6 | bsdO7 | hodgeB5 | hodgeO5 | ymB7 | ymO8
  deriving DecidableEq

abbrev HModel := ATK.Conditional.Hodge.HodgeModel.{0, 0}
abbrev YModel := ATK.Conditional.YangMills.YMModel.{0, 0, 0}

def statement (H : HModel) (Y : YModel) : Endpoint → Prop
  | .rh => RH.produtor
  | .beal => Beal.produtor
  | .nsB3 => NS.ponteB3 ATK.LigacaoNS.modeloNS
  | .nsO3 => NS.produtorO3 ATK.LigacaoNS.modeloNS
  | .pnp => PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  | .modularidade => ATK.LigacaoBSD.Modularidade
  | .mordellWeil => ATK.LigacaoBSD.MordellWeil
  | .bsdB6 => BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  | .bsdO6 => BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  | .bsdO7 => BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  | .hodgeB5 => Hodge.ponteB5 H
  | .hodgeO5 => Hodge.produtorO5 H
  | .ymB7 => YM.ponteB7 Y
  | .ymO8 => YM.produtorO8 Y

theorem exact_fields_iff (H : HModel) (Y : YModel) :
    (∀ i : Endpoint, statement H Y i) ↔ ATK.ClosedMathReal.Lacunas H Y := by
  constructor
  · intro h
    exact ⟨h .rh, h .beal, h .nsB3, h .nsO3, h .pnp, h .modularidade, h .mordellWeil,
      h .bsdB6, h .bsdO6, h .bsdO7, h .hodgeB5, h .hodgeO5, h .ymB7, h .ymO8⟩
  · intro h i
    cases i
    · exact h.rh
    · exact h.beal
    · exact h.nsB3
    · exact h.nsO3
    · exact h.pnp
    · exact h.modularidade
    · exact h.mordellWeil
    · exact h.bsdB6
    · exact h.bsdO6
    · exact h.bsdO7
    · exact h.hodgeB5
    · exact h.hodgeO5
    · exact h.ymB7
    · exact h.ymO8

def initial : Set Endpoint := {Endpoint.nsB3, Endpoint.mordellWeil}

theorem verified_initial (H : HModel) (Y : YModel) :
    ∀ i ∈ initial, statement H Y i := by
  intro i h
  have e : i = .nsB3 ∨ i = .mordellWeil := by simpa [initial] using h
  rcases e with rfl | rfl
  · exact ATK.NSCriterio.criterio
  · exact ATK.MordellWeilGeral.mordellWeil

/-- Already verified O7 → modularity on these exact statements. -/
def modularityRule (H : HModel) (Y : YModel) : Transport (statement H Y) where
  premises := {Endpoint.bsdO7}
  target := .modularidade
  sound h := ATK.BSDContinuationBound.modularidade_of_refined
    (h .bsdO7 (Finset.mem_singleton_self Endpoint.bsdO7))

def verifiedRules (H : HModel) (Y : YModel) : Set (Transport (statement H Y)) :=
  {modularityRule H Y}

theorem modularity_from_o7 (H : HModel) (Y : YModel) (C : Set Endpoint)
    (h : Endpoint.bsdO7 ∈ C) :
    Endpoint.modularidade ∈ deductiveClosure (statement H Y) (verifiedRules H Y) C := by
  intro D hD hR
  apply hR (modularityRule H Y) (Set.mem_singleton _)
  intro i hi
  have eq : i = Endpoint.bsdO7 := by simpa [modularityRule] using hi
  exact eq.symm ▸ hD h

/-- For these registered terms and this verified edge, the actual set does not grow yet. -/
theorem closure_of_initial (H : HModel) (Y : YModel) :
    deductiveClosure (statement H Y) (verifiedRules H Y) initial = initial := by
  ext i
  constructor
  · intro hi
    apply hi initial (fun _ h => h)
    intro r hr hpre
    have eq : r = modularityRule H Y := Set.mem_singleton_iff.mp hr
    subst r
    have impossible := hpre Endpoint.bsdO7 (Finset.mem_singleton_self Endpoint.bsdO7)
    simp [initial] at impossible
  · exact fun hi _ hD _ => hD hi

theorem not_empty_at_initial (H : HModel) (Y : YModel) :
    rigidCore (Set.univ : Set Endpoint)
      (deductiveClosure (statement H Y) (verifiedRules H Y) initial) ≠ ∅ := by
  rw [closure_of_initial]
  intro h
  have hn : Endpoint.bsdO7 ∈ rigidCore (Set.univ : Set Endpoint) initial := by
    simp [rigidCore, initial]
  rw [h] at hn
  exact hn

/-- Reuses the real compositor. Coverage is a required proof, not asserted here. -/
theorem compose_from_verified_coverage (H : HModel) (Y : YModel) (C : Set Endpoint)
    (sound : ∀ i ∈ C, statement H Y i)
    (empty : rigidCore (Set.univ : Set Endpoint)
      (deductiveClosure (statement H Y) (verifiedRules H Y) C) = ∅) :
    ATK.ClosedMathReal.ClosedMathRealAlvo H Y :=
  ATK.ClosedMathReal.closedMath_real ((exact_fields_iff H Y).mp
    (fun i => global_from_empty_core _ _ _ _ sound empty i (Set.mem_univ i)))

end ATK.ConcreteProofGraph

#print axioms ATK.ConcreteProofGraph.exact_fields_iff
#print axioms ATK.ConcreteProofGraph.verified_initial
#print axioms ATK.ConcreteProofGraph.modularity_from_o7
#print axioms ATK.ConcreteProofGraph.closure_of_initial
#print axioms ATK.ConcreteProofGraph.not_empty_at_initial
#print axioms ATK.ConcreteProofGraph.compose_from_verified_coverage

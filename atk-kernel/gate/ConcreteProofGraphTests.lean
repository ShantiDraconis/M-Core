import ATK.ConcreteProofGraph

open ATK.ConcreteProofGraph

example (H : HModel) (Y : YModel) :
    ATK.LigacaoBSD.MordellWeil :=
  verified_initial H Y .mordellWeil (by simp [initial])

example (H : HModel) (Y : YModel) :
    Endpoint.bsdO7 ∉ ATK.ConsolidatedProof.deductiveClosure (statement H Y)
      (verifiedRules H Y) initial := by
  rw [closure_of_initial]
  simp [initial]

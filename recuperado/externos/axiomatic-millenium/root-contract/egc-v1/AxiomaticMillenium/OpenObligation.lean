namespace AxiomaticMillenium

/-- Generated proof skeleton: exact target type only, never a fabricated body. -/
structure OpenObligation where
  id : String
  target : Prop
  source : String

/-- A proof candidate exists only when a real term inhabits the exact target. -/
structure ProofCandidate (o : OpenObligation) where
  term : o.target
  theoremName : Name

end AxiomaticMillenium

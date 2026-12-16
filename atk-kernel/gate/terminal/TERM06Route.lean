import ATK.GeneratingLaws.Composition

example : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto → ATK.LigacaoBSD.Modularidade := ATK.GeneratingLaws.modularity_from_LIAA
#print axioms ATK.GeneratingLaws.modularity_from_LIAA
#print axioms ATK.BSDContinuationBound.modularidade_of_refined

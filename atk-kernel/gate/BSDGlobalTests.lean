import ATK.BSDContinuationBound

example (E : WeierstrassCurve ℚ) (n : ℕ) :
    |E.LFunction n| ≤ (n : ℤ) ^ 2 :=
  ATK.BSDDirichletBound.lFunction_abs_bound E n

example (E : WeierstrassCurve ℚ) :
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) 4 :=
  ATK.BSDDirichletBound.lSeries_summable_four E

example (h : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto) :
    ATK.LigacaoBSD.Modularidade :=
  ATK.BSDContinuationBound.modularidade_of_refined h

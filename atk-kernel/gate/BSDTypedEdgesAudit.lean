import ATK.Intersections.BSDCertifiedEdges
open ATK.Conditional.BSD ATK.Intersections.BSDCertifiedEdges
example : ATK.BSDRefinada.ClayBSDCompleto ↔
    GrossZagierKolyvagin actual ∧ RankOpenQ actual ∧ RefinedOpen actual :=
  full_iff_branches
example : ∃ M : BSDModel.{0}, GrossZagierKolyvagin M ∧ ¬ RankOpenQ M :=
  low_not_high
example : ∃ M : BSDModel.{0}, RankOpenQ M ∧ ¬ GrossZagierKolyvagin M :=
  high_not_low

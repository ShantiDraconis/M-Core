import ATK.Intersections.BSDCertifiedEdges
open ATK.Conditional.BSD ATK.Intersections.BSDCertifiedEdges
example : ATK.BSDRefinada.ClayBSDCompleto ↔
    GrossZagierKolyvagin actual ∧ RankOpen actual ∧ RefinedOpen actual :=
  full_iff_branches
example : ∃ M : BSDModel.{0}, GrossZagierKolyvagin M ∧ ¬ RankOpen M :=
  low_not_high
example : ∃ M : BSDModel.{0}, RankOpen M ∧ ¬ GrossZagierKolyvagin M :=
  high_not_low

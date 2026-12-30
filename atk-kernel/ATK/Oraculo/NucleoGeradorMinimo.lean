import ATK.PontesResiduais20261230
import ATK.BSDRankUnconditionalBridge
import ATK.BealCompleto
import ATK.Termos
import ATK.ModeloPNP

/-!
# Exact generator transports for the terminal nucleus
These terms concern the original statements and discharge only the
implications, not the generators. No artificial conjunction is admitted
as a new independent generator. In particular the rank generator does not
include the separate refined BSD formula.
-/
namespace ATK.Oraculo.NucleoGerador
open ATK.Termos

theorem beal_residual_iff_original :
    ATK.Conditional.Beal.BealConjecture ↔
      ATK.BealFermatDescent.ExclusaoResidualDescida :=
  ATK.BealCompleto.beal_incondicional

/-- One actual Beal producer supplies the old residual and FLT. -/
theorem beal_shared_transport (h : ATK.Conditional.Beal.BealConjecture) :
    ATK.BealFermatDescent.ExclusaoResidualDescida ∧ FermatLastTheorem :=
  ⟨beal_residual_iff_original.mp h, ATK.PontesResiduais.flt_of_bealConjecture (ATK.Conditional.Beal.beal_iff_classical.mpr h)⟩

theorem flt_from_beal_residual (h : ATK.BealFermatDescent.ExclusaoResidualDescida) :
    FermatLastTheorem :=
  (beal_shared_transport (beal_residual_iff_original.mpr h)).2

/-- Universal rank equality, not refined BSD, supplies both rank branches. -/
theorem bsd_rank_original_iff_branches :
    ATK.LigacaoBSD.ClayBSD ↔
      ATK.Conditional.BSD.GrossZagierKolyvagin ATK.BSDRefinada.modeloCompleto ∧
      ATK.Conditional.BSD.RankOpen ATK.BSDRefinada.modeloCompleto :=
  ATK.BSDRankUnconditionalBridge.clay_rank_iff_w06_w07

theorem bsd_high_from_rank (h : ATK.LigacaoBSD.ClayBSD) :
    ATK.Conditional.BSD.RankOpen ATK.BSDRefinada.modeloCompleto :=
  (bsd_rank_original_iff_branches.mp h).2

theorem bsd_low_from_rank (h : ATK.LigacaoBSD.ClayBSD) :
    ATK.Conditional.BSD.GrossZagierKolyvagin ATK.BSDRefinada.modeloCompleto :=
  (bsd_rank_original_iff_branches.mp h).1

theorem bsd_rank_from_branches
    (lo : ATK.Conditional.BSD.GrossZagierKolyvagin ATK.BSDRefinada.modeloCompleto)
    (hi : ATK.Conditional.BSD.RankOpen ATK.BSDRefinada.modeloCompleto) :
    ATK.LigacaoBSD.ClayBSD :=
  bsd_rank_original_iff_branches.mpr ⟨lo, hi⟩

theorem bsd_continuation_from_rank (h : ATK.LigacaoBSD.ClayBSD) :
    ATK.LigacaoBSD.Modularidade :=
  ATK.BSDRankUnconditionalBridge.modularidade_of_rank
    (ATK.BSDRankUnconditionalBridge.rank_iff_clay.mpr h)

/-- Native Hodge partition. This is not a proof of algebraicity, and does
not repair fidelity of an arbitrary model. -/
theorem hodge_original_iff_branches
    (H : ATK.Conditional.Hodge.HodgeModel.{0,0}) :
    ATK.Conditional.Hodge.HodgeConjecture H ↔ Hodge.ponteB5 H ∧ Hodge.produtorO5 H :=
  Hodge.decomposicao H

/-- Reuse the fixed faithful machine model. Cook--Levin is an explicit
premise of this transport, not reasserted by this module. -/
theorem pnp_original_iff_sat
    (hb : ATK.Conditional.PvsNP.CookLevin ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT) :
    ATK.LigacaoPNP.PneNP ↔
      ATK.Conditional.PvsNP.SATNotInP ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT :=
  ATK.ModeloPNP.fiel.symm.trans (PNP.exato hb).symm

#print axioms pnp_original_iff_sat
#print axioms beal_residual_iff_original
#print axioms beal_shared_transport
#print axioms flt_from_beal_residual
#print axioms bsd_rank_original_iff_branches
#print axioms bsd_high_from_rank
#print axioms bsd_low_from_rank
#print axioms bsd_rank_from_branches
#print axioms bsd_continuation_from_rank
#print axioms hodge_original_iff_branches
end ATK.Oraculo.NucleoGerador

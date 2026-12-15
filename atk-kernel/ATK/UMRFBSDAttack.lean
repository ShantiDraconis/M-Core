import ATK.UMRFRealBinding
import ATK.SD001BSDResidualThreshold

namespace ATK.UMRFBSDAttack
open ATK.Conditional.BSD ATK.BSDRefinada ATK.SD001BSDResidualThreshold

theorem classical_rank_iff_directions :
    ATK.LigacaoBSD.ClayBSD ↔
      GrossZagierKolyvagin modeloCompleto ∧
      (UpperRank modeloCompleto ∧ LowerRank modeloCompleto) :=
  ATK.BSDRankUnconditionalBridge.clay_rank_iff_w06_w07.trans
    (and_congr Iff.rfl (rank_open_iff_directions modeloCompleto))

theorem modularity_from_directions
    (hG : GrossZagierKolyvagin modeloCompleto)
    (hu : UpperRank modeloCompleto) (hl : LowerRank modeloCompleto) :
    ATK.LigacaoBSD.Modularidade := by
  have hC := classical_rank_iff_directions.mpr ⟨hG,hu,hl⟩
  exact ATK.BSDRankUnconditionalBridge.modularidade_of_rank
    (ATK.BSDRankUnconditionalBridge.rank_iff_clay.mpr hC)

#print axioms classical_rank_iff_directions
#print axioms modularity_from_directions
end ATK.UMRFBSDAttack

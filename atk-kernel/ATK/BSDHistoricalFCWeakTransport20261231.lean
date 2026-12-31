import ATK.IntegracaoFCBSD
import ATK.BSDRankUnconditionalBridge

/-! Exact #725 consumer transport from the retained canonical native
rank producer, in the same assumptions as the pinned source. The weak
rank conjecture itself is still open. -/
namespace ATK.BSDHistoricalFCWeakTransport
open ATK.LigacaoBSD ATK.BSDRefinada ATK.Conditional.BSD
open ATK.FC.BSD ATK.FC.HasseWeil ATK.IntegracaoFCBSD

theorem native_rank_to_historical_weak (h : BSDRank modeloCompleto) :
    Weak ℚ :=
  clayBSD_weak (ATK.BSDRankUnconditionalBridge.rank_iff_clay.mp h)

theorem historical_weak_to_native_rank (hHW : HasseWeilQ) (hMW : MordellWeilQ)
    (h : Weak ℚ) : BSDRank modeloCompleto :=
  ATK.BSDRankUnconditionalBridge.rank_iff_clay.mpr (weak_clayBSD hHW hMW h)

theorem historical_weak_iff_native_rank (hHW : HasseWeilQ) (hMW : MordellWeilQ) :
    Weak ℚ ↔ BSDRank modeloCompleto :=
  ⟨historical_weak_to_native_rank hHW hMW,native_rank_to_historical_weak⟩

theorem historical_weak_iff_native_branches (hHW : HasseWeilQ) (hMW : MordellWeilQ) :
    Weak ℚ ↔ GrossZagierKolyvagin modeloCompleto ∧ RankOpen modeloCompleto :=
  (clayBSD_iff_weak hHW hMW).symm.trans
    ATK.BSDRankUnconditionalBridge.clay_rank_iff_w06_w07

theorem original_725_replay (hHW : HasseWeilQ) (hMW : MordellWeilQ)
    (h : BSDRank modeloCompleto) : ClayBSD :=
  weak_clayBSD hHW hMW (native_rank_to_historical_weak h)

theorem original_725_replay_branches (hHW : HasseWeilQ) (hMW : MordellWeilQ)
    (hB6 : GrossZagierKolyvagin modeloCompleto) (hO6 : RankOpen modeloCompleto) :
    ClayBSD :=
  original_725_replay hHW hMW (bsd_rank_conditional hB6 hO6)

set_option pp.fullNames true
#print axioms native_rank_to_historical_weak
#print axioms historical_weak_to_native_rank
#print axioms historical_weak_iff_native_rank
#print axioms historical_weak_iff_native_branches
#print axioms original_725_replay
#print axioms original_725_replay_branches
end ATK.BSDHistoricalFCWeakTransport

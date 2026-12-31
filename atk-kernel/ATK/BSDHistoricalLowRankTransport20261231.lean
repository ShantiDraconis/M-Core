import ATK.BSDHistoricalContinuation518
import ATK.BSDGZKTrace

/-! Transport the exact historic #854 proposition, not a fixed-rank
placeholder. The native B6 is the shared real producer; the converse uses
the same continuation premise that appears in the original consumer. -/
namespace ATK.BSDHistoricalLowRankTransport
open ATK.LigacaoBSD ATK.BSDRefinada ATK.BSDGZKTrace
open ATK.Conditional.BSD
open ClayBSDProof.RankDecomposition

theorem historical_continuation_iff (E : WeierstrassCurve ℚ)
    (F : ℂ → ℂ) : ClayBSD.IsContinuation E F ↔ Continuacao E F := by
  refine ⟨fun h => ⟨h.1, fun s hs => (h.2 s hs).2⟩, fun h => ⟨h.1,?_⟩⟩
  exact fun s hs => ⟨ATK.BSDContinuationSummability.summable_of_continuation h hs,h.2 s hs⟩

theorem historical_rank_card_cast (E : CurvaQ) :
    ClayBSD.algebraicRank E.1 = (modeloCompleto.rank E : Cardinal) :=
  Cardinal.toENat_eq_natCast.mp
    (ENat.natCast_toNat (ATK.MordellWeilGeral.mordellWeil E.1 E.2)).symm

theorem historical_order_card_cast (E : CurvaQ)
    (F : ℂ → ℂ) (hF : Continuacao E.1 F) :
    (analyticOrderAt F 1 : Cardinal) = (modeloCompleto.analyticRank E : Cardinal) := by
  rw [← analyticRank_cast_of_continuacao E hF]
  simp

theorem lowRank_of_native_B6 (hB : GrossZagierKolyvagin modeloCompleto) :
    LowRankTheorem := by
  intro E hE F hF hLow
  let x : CurvaQ := ⟨E,hE⟩
  have hc : Continuacao E F := (historical_continuation_iff E F).mp hF
  have hA := analyticRank_cast_of_continuacao x hc
  have hnat : modeloCompleto.analyticRank x ≤ 1 := by
    have : (modeloCompleto.analyticRank x : ℕ∞) ≤ 1 := by rw [hA]; exact hLow
    exact_mod_cast this
  rw [historical_order_card_cast x F hc, historical_rank_card_cast x, hB x hnat]

theorem native_B6_of_lowRank (hC : ContinuationExists) (hL : LowRankTheorem) :
    GrossZagierKolyvagin modeloCompleto := by
  intro x hx
  letI : x.1.IsElliptic := x.2
  obtain ⟨F,hF⟩ := hC x.1
  have hc := (historical_continuation_iff x.1 F).mp hF
  have hA := analyticRank_cast_of_continuacao x hc
  have hLow : analyticOrderAt F 1 ≤ 1 := by
    rw [← hA]
    exact_mod_cast hx
  have h := hL x.1 F hF hLow
  rw [historical_order_card_cast x F hc,historical_rank_card_cast x] at h
  exact_mod_cast h.symm

theorem historical_lowRank_iff_native_B6 (hC : ContinuationExists) :
    LowRankTheorem ↔ GrossZagierKolyvagin modeloCompleto :=
  ⟨native_B6_of_lowRank hC,lowRank_of_native_B6⟩

/-- Exact historic consumer with the canonical remaining B6 producer. -/
theorem original_854_replay (hC : ContinuationExists)
    (hB : GrossZagierKolyvagin modeloCompleto) :
    ClayBSD.Conjecture ↔ ClayBSDProof.RankDecomposition.RankOpen :=
  conjecture_iff_rankOpen hC (lowRank_of_native_B6 hB)

set_option pp.fullNames true
#print axioms historical_continuation_iff
#print axioms historical_rank_card_cast
#print axioms historical_order_card_cast
#print axioms lowRank_of_native_B6
#print axioms native_B6_of_lowRank
#print axioms historical_lowRank_iff_native_B6
#print axioms original_854_replay
end ATK.BSDHistoricalLowRankTransport

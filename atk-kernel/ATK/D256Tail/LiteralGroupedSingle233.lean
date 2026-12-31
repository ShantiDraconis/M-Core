import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi233 : (add (prefixRow Adata Bdata 233) (tailRow Adata Bdata 233)).hi = -314772481668015537567763686226 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

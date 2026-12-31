import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi244 : (add (prefixRow Adata Bdata 244) (tailRow Adata Bdata 244)).hi = 51221784956892621934777787362 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

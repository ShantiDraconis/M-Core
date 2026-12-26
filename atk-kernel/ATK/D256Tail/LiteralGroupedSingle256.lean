import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi256 : (add (prefixRow Adata Bdata 256) (tailRow Adata Bdata 256)).hi = -103636121304467383381444604211 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

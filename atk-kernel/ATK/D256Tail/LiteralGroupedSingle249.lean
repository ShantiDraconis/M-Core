import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi249 : (add (prefixRow Adata Bdata 249) (tailRow Adata Bdata 249)).hi = 343056101127523946518233568993 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

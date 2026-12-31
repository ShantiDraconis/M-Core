import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi235 : (add (prefixRow Adata Bdata 235) (tailRow Adata Bdata 235)).hi = 355823949792622300530466340364 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi253 : (add (prefixRow Adata Bdata 253) (tailRow Adata Bdata 253)).hi = 285165932087125742905471170466 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

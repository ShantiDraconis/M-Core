import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi250 : (add (prefixRow Adata Bdata 250) (tailRow Adata Bdata 250)).hi = -36353113856948753757686911209 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi241 : (add (prefixRow Adata Bdata 241) (tailRow Adata Bdata 241)).hi = -191626023406733161187662291939 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

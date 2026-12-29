import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi238 : (add (prefixRow Adata Bdata 238) (tailRow Adata Bdata 238)).hi = -671377074603952475927870711953 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

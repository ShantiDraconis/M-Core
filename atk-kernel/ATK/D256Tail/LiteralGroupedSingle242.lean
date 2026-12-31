import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi242 : (add (prefixRow Adata Bdata 242) (tailRow Adata Bdata 242)).hi = -91653128958394665095075080277 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

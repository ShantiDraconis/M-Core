import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi236 : (add (prefixRow Adata Bdata 236) (tailRow Adata Bdata 236)).hi = 288772622468546332379859745817 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

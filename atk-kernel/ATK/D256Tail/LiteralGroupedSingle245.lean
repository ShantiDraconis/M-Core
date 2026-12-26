import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi245 : (add (prefixRow Adata Bdata 245) (tailRow Adata Bdata 245)).hi = 28148270249854350089529645392 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

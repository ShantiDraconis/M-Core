import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi239 : (add (prefixRow Adata Bdata 239) (tailRow Adata Bdata 239)).hi = -275735717269523171180859501827 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

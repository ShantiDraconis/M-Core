import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi247 : (add (prefixRow Adata Bdata 247) (tailRow Adata Bdata 247)).hi = 229640158174992840896495044852 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

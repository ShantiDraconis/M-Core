import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi240 : (add (prefixRow Adata Bdata 240) (tailRow Adata Bdata 240)).hi = 139491961584300202660145596600 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

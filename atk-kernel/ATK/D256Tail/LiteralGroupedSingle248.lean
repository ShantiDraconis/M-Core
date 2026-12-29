import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowHi248 : (add (prefixRow Adata Bdata 248) (tailRow Adata Bdata 248)).hi = 116908111278796084350613960436 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

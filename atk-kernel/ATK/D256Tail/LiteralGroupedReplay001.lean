import ATK.D256Tail.LiteralGroupedData
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem rowHi001 : (add (prefixRow Adata Bdata 1) (tailRow Adata Bdata 1)).hi = -3255955897756652531659074101166 := by decide +kernel
theorem rowHi002 : (add (prefixRow Adata Bdata 2) (tailRow Adata Bdata 2)).hi = 4702002359018327032801718158666 := by decide +kernel
theorem rowHi003 : (add (prefixRow Adata Bdata 3) (tailRow Adata Bdata 3)).hi = 3448148832836460699657450310164 := by decide +kernel
theorem rowHi004 : (add (prefixRow Adata Bdata 4) (tailRow Adata Bdata 4)).hi = 256922823342197702263430470534 := by decide +kernel
theorem rowHi005 : (add (prefixRow Adata Bdata 5) (tailRow Adata Bdata 5)).hi = 1626257129742677440225208447108 := by decide +kernel
theorem rowHi006 : (add (prefixRow Adata Bdata 6) (tailRow Adata Bdata 6)).hi = -2479424319586851488655307035583 := by decide +kernel
theorem rowHi007 : (add (prefixRow Adata Bdata 7) (tailRow Adata Bdata 7)).hi = 776566678119117171740195932931 := by decide +kernel
theorem rowHi008 : (add (prefixRow Adata Bdata 8) (tailRow Adata Bdata 8)).hi = -52611722151022521534181639045 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows

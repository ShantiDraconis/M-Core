import ATK.D256Tail.LiteralGroupedRows
import ATK.D256Tail.LiteralEndpointFast
import ATK.ContracaoDN
import ATK.ProdutorO1BurnolNumerics
open Set
namespace ATK.D256Tail.Scaled.LiteralRows

/-- Last explicit obligation: equality of the cached floor coefficient to its exact original sum. -/
theorem certD256_if_B (hB : Bdata = grid0Int) : ATK.ProdutorO1.CertD256 := by
  have hA : Adata = grid1Int := funext Adata_eq_standalone
  obtain ⟨hp,h2,h1,h0⟩ := endpoint_coefficients_fast
  apply certD256_of_grouped_integer
  rw [←hA,←hB,←hp,←h2,←h1,←h0]
  exact groupedFixed_literal_hi

theorem row1098_if_B (hB : Bdata = grid0Int) :
    ATK.AlgebraTerminal.Intervalo.Mem (⨅ N, ATK.Conditional.Riemann.DN N) ATK.ContracaoDN.cert_Dinf_numerico.I :=
  ATK.ContracaoDN.cert_Dinf_numerico_mem (certD256_if_B hB)

theorem row1657_if_B (hB : Bdata = grid0Int) : ATK.ProdutorO1.Q 256 < ATK.ProdutorO1Burnol.C0 :=
  ATK.ProdutorO1Burnol.Q_256_lt_C0 (certD256_if_B hB)

theorem row1982_if_B (hB : Bdata = grid0Int) :
    IsGreatest (ATK.ProdutorO1.Q '' {N : ℕ | (N : ℝ) + 2 ≤ 2 ^ 165}) (ATK.ProdutorO1.Q 1) :=
  ATK.ProdutorO1.isGreatest_cert ATK.ProdutorO1.certD3_proved (certD256_if_B hB)
end ATK.D256Tail.Scaled.LiteralRows
#print axioms ATK.D256Tail.Scaled.LiteralRows.certD256_if_B
#print axioms ATK.D256Tail.Scaled.LiteralRows.row1098_if_B
#print axioms ATK.D256Tail.Scaled.LiteralRows.row1657_if_B
#print axioms ATK.D256Tail.Scaled.LiteralRows.row1982_if_B

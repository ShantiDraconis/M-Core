import ATK.D256Tail.LiteralGroupedRows
import ATK.D256Tail.LiteralEndpointFast
import ATK.D256Tail.LiteralCoefficientEquality
import ATK.ContracaoDN
import ATK.ProdutorO1BurnolNumerics
open Set
namespace ATK.D256Tail.Scaled.LiteralRows

/-- Actual D₂₅₆ bound: numerical row aggregation and coefficient identities checked separately. -/
theorem certD256_literal : ATK.ProdutorO1.CertD256 := by
  have hA : Adata = grid1Int := funext Adata_eq_standalone
  have hB : Bdata = grid0Int := by funext k a; exact Bdata_eq k a
  obtain ⟨hp,h2,h1,h0⟩ := endpoint_coefficients_fast
  apply certD256_of_grouped_integer
  rw [←hA,←hB,←hp,←h2,←h1,←h0]
  exact groupedFixed_literal_hi

theorem row1098_exact : ATK.Conditional.Riemann.DN 256 ≤ 823372 / 10^8 := certD256_literal
theorem row1098_consumer :
    ATK.AlgebraTerminal.Intervalo.Mem (⨅ N, ATK.Conditional.Riemann.DN N) ATK.ContracaoDN.cert_Dinf_numerico.I :=
  ATK.ContracaoDN.cert_Dinf_numerico_mem row1098_exact

theorem row1657_consumer : ATK.ProdutorO1.Q 256 < ATK.ProdutorO1Burnol.C0 :=
  ATK.ProdutorO1Burnol.Q_256_lt_C0 certD256_literal

theorem row1982_consumer :
    IsGreatest (ATK.ProdutorO1.Q '' {N : ℕ | (N : ℝ) + 2 ≤ 2 ^ 165}) (ATK.ProdutorO1.Q 1) :=
  ATK.ProdutorO1.isGreatest_cert ATK.ProdutorO1.certD3_proved certD256_literal

end ATK.D256Tail.Scaled.LiteralRows
#print axioms ATK.D256Tail.Scaled.LiteralRows.certD256_literal
#print axioms ATK.D256Tail.Scaled.LiteralRows.row1098_consumer
#print axioms ATK.D256Tail.Scaled.LiteralRows.row1657_consumer
#print axioms ATK.D256Tail.Scaled.LiteralRows.row1982_consumer

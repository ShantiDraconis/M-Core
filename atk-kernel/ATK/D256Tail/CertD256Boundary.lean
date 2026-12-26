import ATK.D256Tail.HistoricalVector
import ATK.ProdutorO1
open Finset
namespace ATK.D256Tail
/-- Remaining numerical inequality for the concrete historical vector and the new
certified approximation; not an assumption of CertD256 or the Riemann hypothesis. -/
def FiniteUpperD256 : Prop :=
    1-2*(∑ i, ATK.GramBaezDuarte.b 256 i * historicalC i) +
      ATK.OmegaGramRho.quad (approxG 256) historicalC ≤ (82337199996:ℝ)/10^13

theorem certD256_of_finiteUpper (h : FiniteUpperD256) : ATK.ProdutorO1.CertD256 := by
  unfold ATK.ProdutorO1.CertD256
  unfold FiniteUpperD256 at h
  linarith [historical_D256_envelope]

#print axioms certD256_of_finiteUpper
end ATK.D256Tail

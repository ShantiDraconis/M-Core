import ATK.D256Tail.LiteralCoeffBridge00
import ATK.D256Tail.LiteralCoeffBridge01
import ATK.D256Tail.LiteralCoeffBridge02
import ATK.D256Tail.LiteralCoeffBridge03
import ATK.D256Tail.LiteralCoeffBridge04
import ATK.D256Tail.LiteralCoeffBridge05
import ATK.D256Tail.LiteralCoeffBridge06
import ATK.D256Tail.LiteralCoeffBridge07
import ATK.D256Tail.LiteralCoeffBridge08
import ATK.D256Tail.LiteralCoeffBridge09
import ATK.D256Tail.LiteralCoeffBridge10
import ATK.D256Tail.LiteralCoeffBridge11
import ATK.D256Tail.LiteralCoeffBridge12
import ATK.D256Tail.LiteralCoeffBridge13
import ATK.D256Tail.LiteralCoeffBridge14
import ATK.D256Tail.LiteralCoeffBridge15
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq (k : ℕ) : Adata k=grid1Int k := by
  by_cases h0 : k=0
  · subst k
    change (0:ℤ)=grid1Int 0
    unfold grid1Int
    symm
    apply Finset.sum_eq_zero
    intro h hh
    simp [shortWInt]
  by_cases hbig : k>256
  · unfold Adata
    rw [List.getD_eq_default _ _ (by change 257≤k; omega)]
  by_cases h0 : k≤16
  · exact Adata_eq_block00 k (by omega) h0
  by_cases h1 : k≤32
  · exact Adata_eq_block01 k (by omega) h1
  by_cases h2 : k≤48
  · exact Adata_eq_block02 k (by omega) h2
  by_cases h3 : k≤64
  · exact Adata_eq_block03 k (by omega) h3
  by_cases h4 : k≤80
  · exact Adata_eq_block04 k (by omega) h4
  by_cases h5 : k≤96
  · exact Adata_eq_block05 k (by omega) h5
  by_cases h6 : k≤112
  · exact Adata_eq_block06 k (by omega) h6
  by_cases h7 : k≤128
  · exact Adata_eq_block07 k (by omega) h7
  by_cases h8 : k≤144
  · exact Adata_eq_block08 k (by omega) h8
  by_cases h9 : k≤160
  · exact Adata_eq_block09 k (by omega) h9
  by_cases h10 : k≤176
  · exact Adata_eq_block10 k (by omega) h10
  by_cases h11 : k≤192
  · exact Adata_eq_block11 k (by omega) h11
  by_cases h12 : k≤208
  · exact Adata_eq_block12 k (by omega) h12
  by_cases h13 : k≤224
  · exact Adata_eq_block13 k (by omega) h13
  by_cases h14 : k≤240
  · exact Adata_eq_block14 k (by omega) h14
  exact Adata_eq_block15 k (by omega) (by omega)
theorem Bbase_eq (k a : ℕ) (hk : 0<k) (hk' : k≤256) (ha : a<k) : Bbase k a=grid0Int k a := by
  by_cases h0 : k≤16
  · exact Bbase_eq_block00 k a (by omega) h0 ha
  by_cases h1 : k≤32
  · exact Bbase_eq_block01 k a (by omega) h1 ha
  by_cases h2 : k≤48
  · exact Bbase_eq_block02 k a (by omega) h2 ha
  by_cases h3 : k≤64
  · exact Bbase_eq_block03 k a (by omega) h3 ha
  by_cases h4 : k≤80
  · exact Bbase_eq_block04 k a (by omega) h4 ha
  by_cases h5 : k≤96
  · exact Bbase_eq_block05 k a (by omega) h5 ha
  by_cases h6 : k≤112
  · exact Bbase_eq_block06 k a (by omega) h6 ha
  by_cases h7 : k≤128
  · exact Bbase_eq_block07 k a (by omega) h7 ha
  by_cases h8 : k≤144
  · exact Bbase_eq_block08 k a (by omega) h8 ha
  by_cases h9 : k≤160
  · exact Bbase_eq_block09 k a (by omega) h9 ha
  by_cases h10 : k≤176
  · exact Bbase_eq_block10 k a (by omega) h10 ha
  by_cases h11 : k≤192
  · exact Bbase_eq_block11 k a (by omega) h11 ha
  by_cases h12 : k≤208
  · exact Bbase_eq_block12 k a (by omega) h12 ha
  by_cases h13 : k≤224
  · exact Bbase_eq_block13 k a (by omega) h13 ha
  by_cases h14 : k≤240
  · exact Bbase_eq_block14 k a (by omega) h14 ha
  exact Bbase_eq_block15 k a (by omega) hk' ha
theorem Bdata_eq (k a : ℕ) : Bdata k a=grid0Int k a :=
  Bdata_eq_of_base Adata_eq Bbase_eq k a
#print axioms Adata_eq
#print axioms Bdata_eq
end ATK.D256Tail.Scaled.LiteralRows

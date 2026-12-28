import ATK.D256Tail.IntegerInterval
import ATK.Cert.Transc
open MeasureTheory Set Finset Filter Topology
open ATK.Cert
namespace ATK.D256Tail
def atanhI (K : ℕ) (q : ℚ) : IR :=
  ⟨atS K q,atS K q + 2*q^(2*K+1)/((2*K+1)*(1-q^2))⟩
theorem atanhI_correct (K : ℕ) (q : ℚ) (hx0 : (0:ℝ) ≤ q) (hx1 : (q:ℝ) < 1) :
    IR.mem (Real.log (1+(q:ℝ))-Real.log (1-(q:ℝ))) (atanhI K q) := by
  have habs : |(q:ℝ)| < 1 := by rwa [abs_of_nonneg hx0]
  have hS := Real.hasSum_log_sub_log_of_abs_lt_one habs
  set f : ℕ → ℝ := fun k => 2 * (1 / (2 * k + 1)) * (q : ℝ) ^ (2 * k + 1) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have hpart : ((atS K q : ℚ) : ℝ) = ∑ k ∈ Finset.range K, f k := by rw [atS_cast]
  have hbound : (((2 * q ^ (2 * K + 1) / ((2 * K + 1) * (1 - q ^ 2)) : ℚ)) : ℝ) =
      2 * (q : ℝ) ^ (2 * K + 1) / ((2 * K + 1) * (1 - (q : ℝ) ^ 2)) := by push_cast; ring
  have htail : ∑' k, f (k + K) ≤ 2 * (q : ℝ) ^ (2 * K + 1) / ((2 * K + 1) * (1 - (q : ℝ) ^ 2)) := by
    have hx2 : (q : ℝ) ^ 2 < 1 := by nlinarith
    have hgeo : HasSum (fun k : ℕ => 2 * (q : ℝ) ^ (2 * K + 1) / (2 * K + 1) * ((q : ℝ) ^ 2) ^ k)
        (2 * (q : ℝ) ^ (2 * K + 1) / (2 * K + 1) * (1 - (q : ℝ) ^ 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) hx2).mul_left _
    have hle : ∀ k, f (k + K) ≤ 2 * (q : ℝ) ^ (2 * K + 1) / (2 * K + 1) * ((q : ℝ) ^ 2) ^ k := by
      intro k
      simp only [hf]
      have hp : (q : ℝ) ^ (2 * (k + K) + 1) = (q : ℝ) ^ (2 * K + 1) * ((q : ℝ) ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      push_cast
      rw [hp]
      have hden : (2 * K + 1 : ℝ) ≤ 2 * ((k : ℝ) + K) + 1 := by
        have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
      have hpos : 0 ≤ (q : ℝ) ^ (2 * K + 1) * ((q : ℝ) ^ 2) ^ k := by positivity
      rw [show 2 * (q : ℝ) ^ (2 * K + 1) / (2 * K + 1) * ((q : ℝ) ^ 2) ^ k =
        2 * (1 / (2 * K + 1)) * ((q : ℝ) ^ (2 * K + 1) * ((q : ℝ) ^ 2) ^ k) by ring]
      gcongr
    have := (hS.summable.comp_injective (add_left_injective K)).tsum_le_tsum hle hgeo.summable
    rw [hgeo.tsum_eq] at this
    refine this.trans (le_of_eq ?_)
    field_simp
  unfold atanhI IR.mem
  dsimp only
  constructor
  · rw [hpart]; exact sum_le_hasSum (Finset.range K) (fun k _ => hf0 k) hS
  · have hsplit := hS.summable.sum_add_tsum_nat_add K
    rw [hS.tsum_eq] at hsplit
    rw [Rat.cast_add, hbound, hpart, ← hsplit]
    linarith


theorem atanhI_ratio (K : ℕ) (a b : ℕ) (hb : 0<b) (hab : 3*a≤b) :
    IR.mem (Real.log (((b+a:ℕ):ℝ)/((b-a:ℕ):ℝ))) (atanhI K ((a:ℚ)/b)) := by
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hab' : (3:ℝ)*a≤b := by exact_mod_cast hab
  have hlt : a<b := by omega
  have hlt' : (a:ℝ)<b := by exact_mod_cast hlt
  have hq : (( (a:ℚ)/b : ℚ):ℝ)=(a:ℝ)/b := by push_cast; rfl
  have h := atanhI_correct K ((a:ℚ)/b) (by rw [hq]; positivity)
    (by rw [hq]; exact (div_lt_one hb').2 hlt')
  rw [hq] at h
  have e : Real.log (1+(a:ℝ)/b)-Real.log (1-(a:ℝ)/b) =
      Real.log (((b+a:ℕ):ℝ)/((b-a:ℕ):ℝ)) := by
    rw [←Real.log_div (by positivity) (sub_ne_zero.mpr (ne_of_gt ((div_lt_one hb').2 hlt')))]
    congr 1
    rw [Nat.cast_sub hlt.le]
    push_cast
    field_simp
  rw [e] at h
  exact h

theorem dyadic_log (n k : ℕ) (hn : 2^k ≤ n) (hn' : n < 2^(k+1)) :
    IR.mem (Real.log (n:ℝ))
       (IR.add (IR.mul (IR.pt (k:ℚ)) (atanhI 20 (1/3)))
          (atanhI 20 (((n-2^k:ℕ):ℚ)/((n+2^k:ℕ):ℚ)))) := by
  have hp : 0 < (2:ℕ)^k := by positivity
  have hn0 : 0<n := hp.trans_le hn
  have h3 : 3*(n-2^k) ≤ n+2^k := by rw [pow_succ] at hn'; omega
  have h := atanhI_ratio 20 (n-2^k) (n+2^k) (by positivity) h3
  have h2 := atanhI_ratio 20 1 3 (by decide) (by decide)
  norm_num at h2
  have he : Real.log (((n+2^k+(n-2^k):ℕ):ℝ)/((n+2^k-(n-2^k):ℕ):ℝ)) =
       Real.log ((n:ℝ)/(2:ℝ)^k) := by
    congr 1
    rw [show n+2^k+(n-2^k)=2*n by omega,show n+2^k-(n-2^k)=2*2^k by omega]
    push_cast
    simp [mul_div_mul_left]
  rw [he,Real.log_div (by positivity) (by positivity),Real.log_pow] at h
  have hC := IR.mem_mul (IR.mem_pt (k:ℚ)) h2
  have hS := IR.mem_add hC h
  -- preserve the rational denominator as a natural cast
  convert hS using 1
  push_cast
  ring

#print axioms dyadic_log
#print axioms atanhI_correct
#print axioms atanhI_ratio
end ATK.D256Tail

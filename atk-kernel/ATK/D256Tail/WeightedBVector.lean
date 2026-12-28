import ATK.D256Tail.HistoricalVector
import ATK.BaezDuarteVetorB
import ATK.GamaCotas
import ATK.Cert.Transc
open Finset Real
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ATK.D256Tail
open ATK.Cert
open ATK.GramBaezDuarte (b)

def weightNat (i : ℕ) : ℚ :=
  if h : i < 256 then (coeffInt ⟨i,h⟩ : ℚ)/(10000*((i:ℚ)+1)) else 0

theorem weightNat_cast (i : Fin 256) :
    (weightNat i.val : ℝ) = historicalC i / ((i.val:ℝ)+1) := by
  rw [weightNat,dif_pos i.isLt,historicalC]
  push_cast
  have hp : (i.val:ℝ)+1 ≠ 0 := by positivity
  field_simp

/-- One pass computes log n and the signed sum up to n, rounding outwards at each step. -/
def logAccum (w : ℕ → ℚ) : ℕ → IR × IR
  | 0 => (IR.pt 0, IR.pt 0)
  | n+1 =>
    let prev := logAccum w n
    let L := if n=0 then IR.pt 0 else IR.round 64 (IR.add prev.1 (dLog 20 n))
    (L, IR.round 64 (IR.add prev.2 (IR.mul (IR.pt (w n)) L)))

theorem logAccum_correct (w : ℕ → ℚ) (n : ℕ) :
    IR.mem (Real.log (n:ℝ)) (logAccum w n).1 ∧
    IR.mem (∑ i ∈ Finset.range n, (w i:ℝ)*Real.log ((i:ℝ)+1)) (logAccum w n).2 := by
  induction n with
  | zero => simp [logAccum,IR.mem,IR.pt]
  | succ n ih =>
    have hnew : IR.mem (Real.log ((n:ℝ)+1))
        (if n=0 then IR.pt 0 else IR.round 64 (IR.add (logAccum w n).1 (dLog 20 n))) := by
      by_cases hz : n=0
      · subst n; simp [IR.mem,IR.pt]
      · rw [if_neg hz]
        apply IR.mem_round
        have h := mem_dLog 20 (j:=n) (by omega)
        have he := IR.mem_add ih.1 h
        convert he using 1 <;> ring
    constructor
    · simpa only [Nat.cast_succ,logAccum] using hnew
    · rw [Finset.sum_range_succ]
      simp only [logAccum]
      exact IR.mem_round 64 (IR.mem_add ih.2 (IR.mem_mul (IR.mem_pt _) hnew))

/-- log(729/2)=5 log 2 + 6(log 3-log 2), with both increments certified. -/
def logHalfI : IR :=
  IR.add (IR.mul (IR.pt 5) (dLog 20 1)) (IR.mul (IR.pt 6) (dLog 20 2))

theorem logHalfI_correct : IR.mem (Real.log (729/2:ℝ)) logHalfI := by
  have h1 := mem_dLog 20 (j:=1) (by norm_num)
  have h2 := mem_dLog 20 (j:=2) (by norm_num)
  norm_num at h1 h2
  have hsum := IR.mem_add (IR.mem_mul (IR.mem_pt (5:ℚ)) h1)
    (IR.mem_mul (IR.mem_pt (6:ℚ)) h2)
  have he : Real.log (729/2:ℝ) = 5 * Real.log 2 + 6 * (Real.log 3 - Real.log 2) := by
    rw [show (729:ℝ)/2 = 3^6/2 by norm_num, Real.log_div (by positivity) (by norm_num),Real.log_pow]
    norm_num
    <;> ring
  rw [he]
  simpa [logHalfI] using hsum

/-- Both gamma bounds use the same H_364 and log(729/2). -/
def gammaI : IR :=
  ⟨harmonic 364 - logHalfI.hi - 1/(24*364*365),
    harmonic 364 - logHalfI.lo - 1/(24*(365:ℚ)^2)⟩

theorem gammaI_correct : IR.mem eulerMascheroniConstant gammaI := by
  have hu := ATK.GamaCotas.gama_le_u 364
  have hl := ATK.GamaCotas.l_le_gama 363
  unfold ATK.GamaCotas.u at hu
  unfold ATK.GamaCotas.l at hl
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at hu hl
  have hlog := logHalfI_correct
  unfold IR.mem at hlog
  have hlog' : Real.log (729/2:ℝ) = Real.log (364+1/2:ℝ) := by norm_num
  rw [hlog'] at hlog
  unfold gammaI IR.mem
  push_cast
  constructor <;> linarith [hlog.1,hlog.2]

def signedWeight : ℚ := ∑ i ∈ Finset.range 256, weightNat i
def weightedBI : IR :=
  IR.add (logAccum weightNat 256).2 (IR.mul (IR.pt signedWeight) (IR.sub (IR.pt 1) gammaI))

theorem historical_b_expansion :
    (∑ i : Fin 256, b 256 i * historicalC i) =
      (∑ i ∈ Finset.range 256, (weightNat i:ℝ)*Real.log ((i:ℝ)+1)) +
        (signedWeight:ℝ)*(1-eulerMascheroniConstant) := by
  calc
    _ = ∑ i : Fin 256, ((weightNat i.val:ℝ)*Real.log ((i.val:ℝ)+1) +
        (weightNat i.val:ℝ)*(1-eulerMascheroniConstant)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ATK.BaezDuarteVetorB.b_formula,weightNat_cast]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (weightNat i:ℝ)*Real.log ((i:ℝ)+1)) 256,
          Fin.sum_univ_eq_sum_range (fun i : ℕ => (weightNat i:ℝ)) 256]
      unfold signedWeight
      push_cast
      rfl

theorem weightedBI_correct : IR.mem (∑ i : Fin 256, b 256 i * historicalC i) weightedBI := by
  rw [historical_b_expansion]
  unfold weightedBI
  exact IR.mem_add (logAccum_correct weightNat 256).2
    (IR.mem_mul (IR.mem_pt _) (IR.mem_sub (by simpa using IR.mem_pt (1:ℚ)) gammaI_correct))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem weightedBI_rational_bounds :
    (9917557931036:ℚ)/10^13 ≤ weightedBI.lo ∧
      weightedBI.hi ≤ (9917557931061:ℚ)/10^13 := by
  decide +kernel

theorem historical_weighted_b_bounds :
    (9917557931036:ℝ)/10^13 ≤ ∑ i : Fin 256, b 256 i * historicalC i ∧
    (∑ i : Fin 256, b 256 i * historicalC i) ≤ (9917557931061:ℝ)/10^13 := by
  have h := weightedBI_correct
  have hlo : (((9917557931036:ℚ)/10^13):ℝ) ≤ (weightedBI.lo:ℝ) := by exact_mod_cast weightedBI_rational_bounds.1
  have hhi : (weightedBI.hi:ℝ) ≤ (((9917557931061:ℚ)/10^13):ℝ) := by exact_mod_cast weightedBI_rational_bounds.2
  push_cast at hlo hhi
  exact ⟨hlo.trans h.1,h.2.trans hhi⟩

#print axioms logAccum_correct
#print axioms gammaI_correct
#print axioms historical_b_expansion
#print axioms weightedBI_rational_bounds
#print axioms historical_weighted_b_bounds
end ATK.D256Tail

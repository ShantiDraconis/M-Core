import ATK.D256Tail.ZetaReplay

open MeasureTheory Set Finset intervalIntegral
open ATK.Cert
namespace ATK.D256Tail
namespace Scaled

def precision : ℤ := 10^30

theorem precision_pos : 0 < precision := by decide

/-- Exact integer counterpart of the 20-term atanh calculation. -/
def atanhFixed (a b : ℕ) : IV :=
  let v := isum (fun j => rat precision (2*(a:ℤ)^(2*j+1)) ((b:ℤ)^(2*j+1)*(2*(j:ℤ)+1))) 20
  let r := rat precision (2*(a:ℤ)^41*(b:ℤ)^2) ((b:ℤ)^41*41*((b:ℤ)^2-(a:ℤ)^2))
  ⟨v.lo,v.hi+r.hi⟩

theorem atanhFixed_correct (a b : ℕ) (hb : 0<b) (hab : 3*a≤b) :
    mem precision (Real.log (((b+a:ℕ):ℝ)/((b-a:ℕ):ℝ))) (atanhFixed a b) := by
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hlt : a<b := by omega
  have hlt' : (a:ℝ)<b := by exact_mod_cast hlt
  have hab2 : (a:ℤ)^2 < (b:ℤ)^2 := by
    have ha' : (0:ℤ)≤a := by positivity
    have hlt'' : (a:ℤ)<b := by exact_mod_cast hlt
    nlinarith
  have hs := mem_isum (S:=precision)
    (fun j => rat precision (2*(a:ℤ)^(2*j+1)) ((b:ℤ)^(2*j+1)*(2*(j:ℤ)+1)))
    (fun j => 2*(1/(2*(j:ℝ)+1))*((a:ℝ)/b)^(2*j+1)) 20
    (fun j hj => by
      have h := mem_rat precision (2*(a:ℤ)^(2*j+1)) ((b:ℤ)^(2*j+1)*(2*(j:ℤ)+1)) (by positivity)
      push_cast at h
      rw [show (2*(1/(2*(j:ℝ)+1))*((a:ℝ)/b)^(2*j+1)) =
        (2*(a:ℝ)^(2*j+1))/((b:ℝ)^(2*j+1)*(2*(j:ℝ)+1)) by rw [div_pow]; field_simp]
      exact h)
  have hr := mem_rat precision (2*(a:ℤ)^41*(b:ℤ)^2) ((b:ℤ)^41*41*((b:ℤ)^2-(a:ℤ)^2))
    (by positivity)
  have h := atanhI_ratio 20 a b hb hab
  unfold atanhI IR.mem at h
  dsimp only at h
  rw [Rat.cast_add,atS_cast] at h
  have hq : (((a:ℚ)/b:ℚ):ℝ)=(a:ℝ)/b := by push_cast; rfl
  rw [hq] at h
  have he : (((2*((a:ℚ)/b)^41/((41:ℚ)*(1-((a:ℚ)/b)^2)):ℚ):ℝ)) =
    (2*(a:ℝ)^41*(b:ℝ)^2)/((b:ℝ)^41*41*((b:ℝ)^2-(a:ℝ)^2)) := by
    push_cast
    have hne : (b:ℝ)^2-(a:ℝ)^2 ≠ 0 := by nlinarith
    field_simp
    <;> ring
  -- expose the exact rational remainder without evaluating the logarithm
  have hupper : Real.log (((b+a:ℕ):ℝ)/((b-a:ℕ):ℝ)) ≤
      (∑ j ∈ Finset.range 20, 2*(1/(2*(j:ℝ)+1))*((a:ℝ)/b)^(2*j+1)) +
      (2*(a:ℝ)^41*(b:ℝ)^2)/((b:ℝ)^41*41*((b:ℝ)^2-(a:ℝ)^2)) := by
    have hu := (atanhI_ratio 20 a b hb hab).2
    unfold atanhI at hu
    dsimp only at hu
    rw [Rat.cast_add,atS_cast,hq] at hu
    norm_num only [Nat.reduceMul,Nat.reduceAdd,Nat.cast_ofNat] at hu
    rw [he] at hu
    exact hu
  have hlower : (∑ j ∈ Finset.range 20, 2*(1/(2*(j:ℝ)+1))*((a:ℝ)/b)^(2*j+1)) ≤
      Real.log (((b+a:ℕ):ℝ)/((b-a:ℕ):ℝ)) := by
    have hl := (atanhI_ratio 20 a b hb hab).1
    unfold atanhI at hl
    rw [atS_cast,hq] at hl
    exact hl
  have hp : (0:ℝ)≤precision := by exact_mod_cast precision_pos.le
  unfold mem at hs hr ⊢
  unfold atanhFixed
  dsimp only
  push_cast at hr hlower hupper ⊢
  constructor
  · exact hs.1.trans (mul_le_mul_of_nonneg_right hlower hp)
  · have H := mul_le_mul_of_nonneg_right hupper hp
    linarith [hs.2,hr.2]

def logFixed (n : ℕ) : IV :=
  if n=0 then ⟨0,0⟩ else
    let k := n.log2
    add (scale (atanhFixed 1 3) k 1) (atanhFixed (n-2^k) (n+2^k))

theorem logFixed_correct (n : ℕ) : mem precision (Real.log (n:ℝ)) (logFixed n) := by
  by_cases hn : n=0
  · simp [hn,logFixed,mem]
  · let k := n.log2
    have hp : 2^k≤n := (Nat.le_log2 hn).1 (le_refl k)
    have hp' : n<2^(k+1) := (Nat.log2_lt hn).1 (Nat.lt_succ_self k)
    have h3 : 3*(n-2^k) ≤ n+2^k := by rw [pow_succ] at hp'; omega
    have h := atanhFixed_correct (n-2^k) (n+2^k) (by positivity) h3
    have h2 := atanhFixed_correct 1 3 (by decide) (by decide)
    norm_num at h2
    have he : Real.log (((n+2^k+(n-2^k):ℕ):ℝ)/((n+2^k-(n-2^k):ℕ):ℝ)) =
      Real.log ((n:ℝ)/(2:ℝ)^k) := by
      congr 1
      rw [show n+2^k+(n-2^k)=2*n by omega,show n+2^k-(n-2^k)=2*2^k by omega]
      push_cast
      simp [mul_div_mul_left]
    rw [he,Real.log_div (by exact_mod_cast hn) (by positivity),Real.log_pow] at h
    have hC := mem_scale (p:=(k:ℤ)) (q:=1) (by decide) h2
    have hS := mem_add hC h
    rw [logFixed,if_neg hn]
    change mem precision _ (add (scale (atanhFixed 1 3) k 1) _)
    convert hS using 1
    push_cast
    ring

/-- Finite integer sum with the exact integral-test remainder endpoints. -/
def zetaFixedAt (j M : ℕ) : IV :=
  let v := isum (fun n => rat precision 1 (((n:ℤ)+2)^(j+2))) (M-1)
  let l := rat precision 1 (((j:ℤ)+1)*((M:ℤ)+1)^(j+1))
  let r := rat precision 1 (((j:ℤ)+1)*(M:ℤ)^(j+1))
  ⟨v.lo+l.lo,v.hi+r.hi⟩

theorem zetaFixedAt_correct (j M : ℕ) (hM : 1≤M) :
    mem precision (ztail j) (zetaFixedAt j M) := by
  have hv := mem_isum (S:=precision) (fun n => rat precision 1 (((n:ℤ)+2)^(j+2)))
    (fun n => 1/(((n+2:ℕ):ℝ)^(j+2))) (M-1)
    (fun n hn => by
      have h := mem_rat precision 1 (((n:ℤ)+2)^(j+2)) (by positivity)
      push_cast at h ⊢
      exact h)
  have hl := mem_rat precision 1 (((j:ℤ)+1)*((M:ℤ)+1)^(j+1)) (by positivity)
  have hr := mem_rat precision 1 (((j:ℤ)+1)*(M:ℤ)^(j+1)) (by positivity)
  have ht := ztail_remainder j M hM
  have he : ztail j = (∑ n ∈ Finset.range (M-1),1/(((n+2:ℕ):ℝ)^(j+2))) +
       ∑' n : ℕ, 1/(((n+M+1:ℕ):ℝ)^(j+2)) := by
    unfold ztail
    rw [←(ztail_summable j).sum_add_tsum_nat_add (M-1)]
    congr 1
    apply tsum_congr
    intro n
    rw [show n+(M-1)+2=n+M+1 by omega]
  have hp : (0:ℝ)≤precision := by exact_mod_cast precision_pos.le
  unfold zetaFixedAt mem at *
  rw [he]
  dsimp only
  push_cast at hv hl hr ht ⊢
  constructor
  · have H := mul_le_mul_of_nonneg_right ht.1 hp
    linarith [hv.1,hl.1]
  · have H := mul_le_mul_of_nonneg_right ht.2 hp
    linarith [hv.2,hr.2]

end Scaled
#print axioms Scaled.atanhFixed_correct
#print axioms Scaled.logFixed_correct
#print axioms Scaled.zetaFixedAt_correct
end ATK.D256Tail

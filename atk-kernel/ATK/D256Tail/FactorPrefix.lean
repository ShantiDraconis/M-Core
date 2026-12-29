import ATK.D256Tail.SmallLogTable
open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail.Scaled
set_option maxHeartbeats 0

def logProd (a b : ℕ) : IV := add (smallLog a) (smallLog b)
theorem logProd_correct (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    mem precision (Real.log ((a*b:ℕ):ℝ)) (logProd a b) := by
  unfold logProd
  push_cast
  rw [Real.log_mul (by positivity) (by positivity)]
  exact mem_add (smallLog_correct a) (smallLog_correct b)

def factJump (h k a b : ℕ) : IV :=
  let i := a*b-1
  add (scale (logProd a b) (dC h k i) (h*k))
    (rat precision (dD h k i) (i+1))

theorem factJump_correct (h k a b : ℕ) (hh : 0<h) (hk : 0<k)
    (ha : 0<a) (hb : 0<b) :
    let i := a*b-1
    mem precision ((jumpC h k (i+1)-jumpC h k i)*prefixL (i+1)/(h*k) +
       (jumpD h k (i+1)-jumpD h k i)*prefixR (i+1)) (factJump h k a b) := by
  dsimp only
  let i := a*b-1
  have hi : i+1=a*b := Nat.sub_add_cancel (Nat.mul_pos ha hb)
  have hlog : mem precision (Real.log ((i+1:ℕ):ℝ)) (logProd a b) := by
    rw [hi]; exact logProd_correct a b ha hb
  have h1 := mem_scale (p:=dC h k i) (q:=(h:ℤ)*k) (by positivity) hlog
  have h2 := mem_rat precision (dD h k i) ((i:ℤ)+1) (by positivity)
  have H := mem_add h1 h2
  unfold factJump
  change mem precision _ (add (scale (logProd a b) (dC h k i) ((h:ℤ)*k)) _)
  unfold prefixL prefixR
  push_cast at H
  rw [dC_cast,dD_cast] at H
  convert H using 1
  push_cast
  ring

def factSparse (h k n : ℕ) : IV :=
  add (isum (fun j => factJump h k h (j+1)) (n/h))
      (isum (fun j => if h∣k*(j+1) then ⟨0,0⟩ else factJump h k k (j+1)) (n/k))

theorem factSparse_correct (h k n : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision
      (∑ i ∈ (Finset.range n).filter (fun i => h∣i+1 ∨ k∣i+1),
      ((jumpC h k (i+1)-jumpC h k i)*prefixL (i+1)/(h*k) +
       (jumpD h k (i+1)-jumpD h k i)*prefixR (i+1))) (factSparse h k n) := by
  rw [sum_sparse_grid h k n hh hk]
  unfold factSparse
  apply mem_add
  · apply mem_isum
    intro j hj
    exact factJump_correct h k h (j+1) hh hk hh (by omega)
  · apply mem_isum
    intro j hj
    by_cases he : h∣k*(j+1)
    · simp [he,mem]
    · simpa [he] using factJump_correct h k k (j+1) hh hk hk (by omega)

def logTriple (h k : ℕ) : IV := add (smallLog 2) (logProd h k)
theorem logTriple_correct (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision (Real.log ((2*(h*k):ℕ):ℝ)) (logTriple h k) := by
  unfold logTriple
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity)]
  exact mem_add (smallLog_correct 2) (by simpa only [Nat.cast_mul] using logProd_correct h k hh hk)

def factorPrefix (h k : ℕ) : IV :=
  let P := h*k
  sub (sub (add (rat precision 2 1) (factSparse h k (2*P-1)))
    (scale (logTriple h k) (JC h k (2*P-1)) P))
    (rat precision (JD h k (2*P-1)) (2*P))

theorem factorPrefix_correct (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision ((1/((h:ℝ)*k))*(∫ u in (0:ℝ)..2, profile h k (h*k) u/u^2)) (factorPrefix h k) := by
  have hp : (0:ℝ)<(h:ℝ)*k := by positivity
  have hs := factSparse_correct h k (2*(h*k)-1) hh hk
  have h1 := mem_scale (p:=JC h k (2*(h*k)-1)) (q:=((h*k:ℕ):ℤ)) (by positivity)
    (logTriple_correct h k hh hk)
  have h2 := mem_rat precision (JD h k (2*(h*k)-1)) ((2*(h*k):ℕ):ℤ) (by positivity)
  have H := mem_sub (mem_sub (mem_add (mem_rat precision 2 1 (by decide)) hs) h1) h2
  rw [prefix_telescoped h k hh hk]
  unfold factorPrefix
  push_cast at H
  rw [JC_cast,JD_cast] at H
  convert H using 1
  unfold prefixL prefixR
  push_cast
  have esum : (1/((h:ℝ)*k))*(∑ i ∈ (Finset.range (2*(h*k)-1)).filter (fun i => h∣i+1 ∨ k∣i+1),
      ((jumpC h k (i+1)-jumpC h k i)*Real.log ((i+1:ℕ):ℝ)+
      ((h:ℝ)*k)*(jumpD h k (i+1)-jumpD h k i)*(1/((i+1:ℕ):ℝ)))) =
      ∑ i ∈ (Finset.range (2*(h*k)-1)).filter (fun i => h∣i+1 ∨ k∣i+1),
      ((jumpC h k (i+1)-jumpC h k i)*Real.log ((i+1:ℕ):ℝ)/(h*k)+
      (jumpD h k (i+1)-jumpD h k i)*(1/((i+1:ℕ):ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp
    <;> ring
  push_cast at esum
  rw [mul_add,esum]
  field_simp
  <;> ring
  push_cast
  rfl

#print axioms factorPrefix_correct
end ATK.D256Tail.Scaled

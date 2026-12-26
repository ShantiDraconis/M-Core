import ATK.D256Tail.SparseBreakpoints
import ATK.D256Tail.ZetaTable
open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail.Scaled
set_option maxHeartbeats 0

def coefLookup (e j : ℕ) : IV :=
  scale (zetaLookup j) ((-1:ℤ)^j*((j:ℤ)+1)) ((j:ℤ)+e+1)

theorem coefLookup_correct (e j : ℕ) : mem precision (zcoef j/((j:ℝ)+e+1)) (coefLookup e j) := by
  have h := mem_scale (p:=(-1:ℤ)^j*((j:ℤ)+1)) (q:=(j:ℤ)+e+1) (by positivity) (zetaLookup_correct j)
  unfold coefLookup zcoef
  convert h using 1
  push_cast
  ring

def primLookup (e a b : ℕ) : IV :=
  scale (horner (coefLookup e) a b 60 0) ((a:ℤ)^(e+1)) ((b:ℤ)^(e+1))

theorem primLookup_correct (e a b : ℕ) (hb : 0<b) :
    mem precision (momentPrimitive e 60 ((a:ℝ)/b)) (primLookup e a b) := by
  have h := mem_momentPrimitive (S:=precision) (a:=(a:ℤ)) (b:=(b:ℤ)) (by exact_mod_cast hb) e 60
    (coefLookup e) (fun j _ => coefLookup_correct e j)
  push_cast at h
  exact h

def JC (h k n : ℕ) : ℤ := (h:ℤ)*((n/h:ℕ):ℤ)+(k:ℤ)*((n/k:ℕ):ℤ)
def JD (h k n : ℕ) : ℤ := ((n/h:ℕ):ℤ)*((n/k:ℕ):ℤ)
def dC (h k i : ℕ) : ℤ := JC h k (i+1)-JC h k i
def dD (h k i : ℕ) : ℤ := JD h k (i+1)-JD h k i

theorem JC_cast (h k n : ℕ) : (JC h k n:ℝ)=jumpC h k n := by unfold JC jumpC; push_cast; rfl
theorem JD_cast (h k n : ℕ) : (JD h k n:ℝ)=jumpD h k n := by unfold JD jumpD; push_cast; rfl
theorem dC_cast (h k i : ℕ) : (dC h k i:ℝ)=jumpC h k (i+1)-jumpC h k i := by simp [dC,JC_cast]
theorem dD_cast (h k i : ℕ) : (dD h k i:ℝ)=jumpD h k (i+1)-jumpD h k i := by simp [dD,JD_cast]

def sparseSum (h k n : ℕ) (F : ℕ → IV) : IV :=
  add (isum (fun j => F (h*(j+1)-1)) (n/h))
      (isum (fun j => if h∣k*(j+1) then ⟨0,0⟩ else F (k*(j+1)-1)) (n/k))

theorem sparseSum_correct (h k n : ℕ) (hh : 0<h) (hk : 0<k)
    (F : ℕ → IV) (G : ℕ → ℝ) (hf : ∀ i, mem precision (G i) (F i)) :
    mem precision (∑ i ∈ (Finset.range n).filter (fun i => h∣i+1 ∨ k∣i+1), G i)
      (sparseSum h k n F) := by
  rw [sum_sparse_grid h k n hh hk G]
  apply mem_add
  · apply mem_isum
    intro i hi
    exact hf _
  · apply mem_isum
    intro i hi
    by_cases he : h∣k*(i+1)
    · simp [he,mem]
    · simpa [he] using hf (k*(i+1)-1)

def prefixJump (h k i : ℕ) : IV :=
  add (scale (logFixed (i+1)) (dC h k i) (h*k))
    (rat precision (dD h k i) (i+1))

theorem prefixJump_correct (h k i : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision ((jumpC h k (i+1)-jumpC h k i)*prefixL (i+1)/(h*k) +
       (jumpD h k (i+1)-jumpD h k i)*prefixR (i+1)) (prefixJump h k i) := by
  have h1 := mem_scale (p:=dC h k i) (q:=(h:ℤ)*k) (by positivity) (logFixed_correct (i+1))
  have h2 := mem_rat precision (dD h k i) ((i:ℤ)+1) (by positivity)
  have H := mem_add h1 h2
  unfold prefixJump prefixL prefixR
  push_cast at H
  rw [dC_cast,dD_cast] at H
  convert H using 1
  push_cast
  ring

def tailJump (h k i : ℕ) : IV :=
  sub (scale (primLookup 1 (i+1) (h*k)) (dC h k i) 1)
      (scale (primLookup 0 (i+1) (h*k)) (dD h k i) 1)

theorem tailJump_correct (h k i : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision ((jumpC h k (i+1)-jumpC h k i)*momentPrimitive 1 60 (((i+1:ℕ):ℝ)/(h*k)) -
       (jumpD h k (i+1)-jumpD h k i)*momentPrimitive 0 60 (((i+1:ℕ):ℝ)/(h*k))) (tailJump h k i) := by
  have a := mem_scale (p:=dC h k i) (q:=1) (by decide) (primLookup_correct 1 (i+1) (h*k) (by positivity))
  have b := mem_scale (p:=dD h k i) (q:=1) (by decide) (primLookup_correct 0 (i+1) (h*k) (by positivity))
  have H := mem_sub a b
  unfold tailJump
  push_cast at H
  rw [dC_cast,dD_cast] at H
  push_cast
  convert H using 1 <;> ring

def prefixPair (h k : ℕ) : IV :=
  let P := h*k
  sub (sub (add (rat precision 2 1) (sparseSum h k (2*P-1) (prefixJump h k)))
    (scale (logFixed (2*P)) (JC h k (2*P-1)) P))
    (rat precision (JD h k (2*P-1)) (2*P))

theorem prefixPair_correct (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision ((1/((h:ℝ)*k))*(∫ u in (0:ℝ)..2, profile h k (h*k) u/u^2)) (prefixPair h k) := by
  have hp : (0:ℝ)<(h:ℝ)*k := by positivity
  have hs := sparseSum_correct h k (2*(h*k)-1) hh hk (prefixJump h k) _
    (fun i => prefixJump_correct h k i hh hk)
  have h1 := mem_scale (p:=JC h k (2*(h*k)-1)) (q:=((h*k:ℕ):ℤ)) (by positivity)
    (logFixed_correct (2*(h*k)))
  have h2 := mem_rat precision (JD h k (2*(h*k)-1)) ((2*(h*k):ℕ):ℤ) (by positivity)
  have H := mem_sub (mem_sub (mem_add (mem_rat precision 2 1 (by decide)) hs) h1) h2
  rw [prefix_telescoped h k hh hk]
  unfold prefixPair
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
  -- expand the outer division, then use the exact sum identity
  push_cast at esum
  rw [mul_add,esum]
  field_simp
  <;> ring
  push_cast
  rfl

def tailPair (h k : ℕ) : IV :=
  let P := h*k
  scale (add (add (sub (scale (primLookup 2 1 1) P 1)
      (scale (primLookup 1 1 1) (JC h k (P-1)) 1))
      (scale (primLookup 0 1 1) (JD h k (P-1)) 1))
      (sparseSum h k (P-1) (tailJump h k))) 1 P

theorem tailPair_correct (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision ((1/((h:ℝ)*k))*separatedTail h k (h*k) 60) (tailPair h k) := by
  have hs := sparseSum_correct h k (h*k-1) hh hk (tailJump h k) _
    (fun i => tailJump_correct h k i hh hk)
  have h2 := mem_scale (p:=((h*k:ℕ):ℤ)) (q:=1) (by decide) (primLookup_correct 2 1 1 (by decide))
  have h1 := mem_scale (p:=JC h k (h*k-1)) (q:=1) (by decide) (primLookup_correct 1 1 1 (by decide))
  have h0 := mem_scale (p:=JD h k (h*k-1)) (q:=1) (by decide) (primLookup_correct 0 1 1 (by decide))
  have H := mem_scale (p:=1) (q:=((h*k:ℕ):ℤ)) (by positivity) (mem_add (mem_add (mem_sub h2 h1) h0) hs)
  rw [contracted_telescoped h k 60 hh hk]
  unfold tailPair
  push_cast at H
  rw [JC_cast,JD_cast] at H
  simp only [Nat.cast_one,Int.cast_one,div_one,one_mul,mul_one] at H
  push_cast
  convert H using 1 <;> ring

def pairFixed (h k : ℕ) : IV := add (prefixPair h k) (tailPair h k)

theorem pairFixed_correct (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision (gramApprox h k (h*k)) (pairFixed h k) := by
  unfold pairFixed gramApprox
  push_cast
  rw [mul_add]
  exact mem_add (prefixPair_correct h k hh hk) (tailPair_correct h k hh hk)

#print axioms pairFixed_correct
end ATK.D256Tail.Scaled

import ATK.D256Tail.QuadReplay
open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail.Scaled.Cached
set_option maxHeartbeats 0
variable (L : ℕ → IV) (hL : ∀ n : ℕ, mem precision (Real.log (n:ℝ)) (L n))
variable (F : ℕ → ℕ → ℕ → IV) (hF : ∀ e a b : ℕ, 0<b → mem precision (momentPrimitive e 60 ((a:ℝ)/b)) (F e a b))
def prefixJump (h k i : ℕ) : IV :=
  add (scale (L (i+1)) (dC h k i) (h*k))
    (rat precision (dD h k i) (i+1))

include hL in
theorem prefixJump_correct (h k i : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision ((jumpC h k (i+1)-jumpC h k i)*prefixL (i+1)/(h*k) +
       (jumpD h k (i+1)-jumpD h k i)*prefixR (i+1)) (prefixJump L h k i) := by
  have h1 := mem_scale (p:=dC h k i) (q:=(h:ℤ)*k) (by positivity) (hL (i+1))
  have h2 := mem_rat precision (dD h k i) ((i:ℤ)+1) (by positivity)
  have H := mem_add h1 h2
  unfold prefixJump prefixL prefixR
  push_cast at H
  rw [dC_cast,dD_cast] at H
  convert H using 1
  push_cast
  ring

def tailJump (h k i : ℕ) : IV :=
  sub (scale (F 1 (i+1) (h*k)) (dC h k i) 1)
      (scale (F 0 (i+1) (h*k)) (dD h k i) 1)

include hF in
theorem tailJump_correct (h k i : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision ((jumpC h k (i+1)-jumpC h k i)*momentPrimitive 1 60 (((i+1:ℕ):ℝ)/(h*k)) -
       (jumpD h k (i+1)-jumpD h k i)*momentPrimitive 0 60 (((i+1:ℕ):ℝ)/(h*k))) (tailJump F h k i) := by
  have a := mem_scale (p:=dC h k i) (q:=1) (by decide) (hF 1 (i+1) (h*k) (by positivity))
  have b := mem_scale (p:=dD h k i) (q:=1) (by decide) (hF 0 (i+1) (h*k) (by positivity))
  have H := mem_sub a b
  unfold tailJump
  push_cast at H
  rw [dC_cast,dD_cast] at H
  push_cast
  convert H using 1 <;> ring

def prefixPair (h k : ℕ) : IV :=
  let P := h*k
  sub (sub (add (rat precision 2 1) (sparseSum h k (2*P-1) (prefixJump L h k)))
    (scale (L (2*P)) (JC h k (2*P-1)) P))
    (rat precision (JD h k (2*P-1)) (2*P))

include hL in
theorem prefixPair_correct (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision ((1/((h:ℝ)*k))*(∫ u in (0:ℝ)..2, profile h k (h*k) u/u^2)) (prefixPair L h k) := by
  have hp : (0:ℝ)<(h:ℝ)*k := by positivity
  have hs := sparseSum_correct h k (2*(h*k)-1) hh hk (prefixJump L h k) _
    (fun i => prefixJump_correct L hL h k i hh hk)
  have h1 := mem_scale (p:=JC h k (2*(h*k)-1)) (q:=((h*k:ℕ):ℤ)) (by positivity)
    (hL (2*(h*k)))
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
  scale (add (add (sub (scale (F 2 1 1) P 1)
      (scale (F 1 1 1) (JC h k (P-1)) 1))
      (scale (F 0 1 1) (JD h k (P-1)) 1))
      (sparseSum h k (P-1) (tailJump F h k))) 1 P

include hF in
theorem tailPair_correct (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision ((1/((h:ℝ)*k))*separatedTail h k (h*k) 60) (tailPair F h k) := by
  have hs := sparseSum_correct h k (h*k-1) hh hk (tailJump F h k) _
    (fun i => tailJump_correct F hF h k i hh hk)
  have h2 := mem_scale (p:=((h*k:ℕ):ℤ)) (q:=1) (by decide) (hF 2 1 1 (by decide))
  have h1 := mem_scale (p:=JC h k (h*k-1)) (q:=1) (by decide) (hF 1 1 1 (by decide))
  have h0 := mem_scale (p:=JD h k (h*k-1)) (q:=1) (by decide) (hF 0 1 1 (by decide))
  have H := mem_scale (p:=1) (q:=((h*k:ℕ):ℤ)) (by positivity) (mem_add (mem_add (mem_sub h2 h1) h0) hs)
  rw [contracted_telescoped h k 60 hh hk]
  unfold tailPair
  push_cast at H
  rw [JC_cast,JD_cast] at H
  simp only [Nat.cast_one,Int.cast_one,div_one,one_mul,mul_one] at H
  push_cast
  convert H using 1 <;> ring

def pairFixed (h k : ℕ) : IV := add (prefixPair L h k) (tailPair F h k)

include hL hF in
theorem pairFixed_correct (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision (gramApprox h k (h*k)) (pairFixed L F h k) := by
  unfold pairFixed gramApprox
  push_cast
  rw [mul_add]
  exact mem_add (prefixPair_correct L hL h k hh hk) (tailPair_correct F hF h k hh hk)



def primReduced (F : ℕ → ℕ → ℕ → IV) (e a b : ℕ) : IV :=
  let d := Nat.gcd a b
  F e (a/d) (b/d)

include hF in
theorem primReduced_correct (e a b : ℕ) (hb : 0<b) :
    mem precision (momentPrimitive e 60 ((a:ℝ)/b)) (primReduced F e a b) := by
  let d := Nat.gcd a b
  have hd : 0<d := Nat.gcd_pos_of_pos_right a hb
  have hb' : 0<b/d := Nat.div_gcd_pos_of_pos_right a hb
  have ea : d*(a/d)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have eb : d*(b/d)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hbR : (0:ℝ)<((b/d:ℕ):ℝ) := by exact_mod_cast hb'
  have h := hF e (a/d) (b/d) hb'
  unfold primReduced
  change mem precision _ (F e (a/d) (b/d))
  have he : (a:ℝ)/b = ((a/d:ℕ):ℝ)/((b/d:ℕ):ℝ) := by
    have era : (d:ℝ)*((a/d:ℕ):ℝ) = a := by exact_mod_cast ea
    have erb : (d:ℝ)*((b/d:ℕ):ℝ) = b := by exact_mod_cast eb
    rw [←era,←erb]
    field_simp
  rw [he]
  exact h

#print axioms pairFixed_correct
#print axioms primReduced_correct
end ATK.D256Tail.Scaled.Cached

import ATK.D256Tail.LogInterval
open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail
namespace Scaled

/-- Recursive sum in exact scaled integers. No real-number evaluation occurs. -/
def isum (f : ℕ → IV) : ℕ → IV
  | 0 => ⟨0,0⟩
  | n+1 => add (isum f n) (f n)

theorem mem_isum {S : ℤ} (f : ℕ → IV) (g : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, mem S (g i) (f i)) :
    mem S (∑ i ∈ Finset.range n, g i) (isum f n) := by
  induction n with
  | zero => simp [isum,mem]
  | succ n ih =>
    rw [Finset.sum_range_succ,isum]
    exact mem_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

/-- Horner evaluation encoded as a right fold over a finite interval of indices. -/
def horner (f : ℕ → IV) (a b : ℤ) : ℕ → ℕ → IV
  | 0, _ => ⟨0,0⟩
  | m+1, j => add (f j) (scale (horner f a b m (j+1)) a b)

theorem mem_horner {S a b : ℤ} (hb : 0<b) (f : ℕ → IV) (g : ℕ → ℝ)
    (m j : ℕ) (h : ∀ i < m, mem S (g (j+i)) (f (j+i))) :
    mem S (∑ i ∈ Finset.range m, g (j+i)*((a:ℝ)/b)^i) (horner f a b m j) := by
  induction m generalizing j with
  | zero => simp [horner,mem]
  | succ m ih =>
    have hh : ∀ i < m, mem S (g (j+1+i)) (f (j+1+i)) := by
      intro i hi
      have e := h (i+1) (Nat.succ_lt_succ hi)
      simpa [Nat.add_assoc,Nat.add_comm i 1] using e
    have h0 := h 0 (Nat.zero_lt_succ m)
    simp only [Nat.add_zero] at h0
    have hs := mem_scale hb (ih (j+1) hh)
      (p:=a)
    have hs' := mem_add h0 hs
    rw [horner]
    refine Eq.subst (motive := fun x => mem S x _) ?_ hs'
    rw [Finset.sum_range_succ',pow_zero,mul_one,Finset.sum_mul]
    simp_rw [pow_succ]
    rw [Finset.sum_div,Nat.add_zero,add_comm (g j)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [show j+(i+1)=j+1+i by omega]
    ring

/-- Actual moment primitive is obtained by scaling the certified Horner polynomial. -/
theorem mem_momentPrimitive {S a b : ℤ} (hb : 0<b) (e m : ℕ) (f : ℕ → IV)
    (hf : ∀ j < m, mem S (zcoef j/((j:ℝ)+e+1)) (f j)) :
    mem S (momentPrimitive e m ((a:ℝ)/b))
      (scale (horner f a b m 0) (a^(e+1)) (b^(e+1))) := by
  have ho := mem_horner (a:=a) hb f (fun j => zcoef j/((j:ℝ)+e+1)) m 0
    (by simpa only [Nat.zero_add] using hf)
  simp only [Nat.zero_add] at ho
  have hs := mem_scale (show 0<b^(e+1) by positivity) ho (p:=a^(e+1))
  convert hs using 1
  unfold momentPrimitive
  push_cast
  rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show j+e+1=j+(e+1) by omega,pow_add,div_pow]
  ring

end Scaled
#print axioms Scaled.mem_isum
#print axioms Scaled.mem_horner
#print axioms Scaled.mem_momentPrimitive
end ATK.D256Tail

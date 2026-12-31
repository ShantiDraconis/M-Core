import ATK.D256Tail.FinalGroupedFormula
open Finset
namespace ATK.D256Tail.Scaled
set_option maxHeartbeats 0

def den256 : ℤ := (10^8:ℤ)*(L256:ℤ)
theorem den256_pos : 0<den256 := by unfold den256; positivity [L256_pos]

def logGridFixed (k : ℕ) : IV :=
  sub (isum (fun j => smallLog (j+1)) (2*k-1))
      (scale (smallLog (2*k)) ((2*k-1:ℕ):ℤ) 1)

theorem logGridFixed_correct (k : ℕ) :
    mem precision (logGrid k) (logGridFixed k) := by
  unfold logGridFixed logGrid
  have hl := mem_isum (S:=precision) (fun j => smallLog (j+1)) (fun j => Real.log ((j+1:ℕ):ℝ)) (2*k-1)
    (fun j hj => smallLog_correct (j+1))
  have hr := mem_scale (p:=((2*k-1:ℕ):ℤ)) (q:=1) (by decide) (smallLog_correct (2*k))
  have H := mem_sub hl hr
  push_cast at H
  convert H using 1
  push_cast
  ring

def prefixRow (A : ℕ → ℤ) (B : ℕ → ℕ → ℤ) (k : ℕ) : IV :=
   add (scale (logGridFixed k) (2*A k) den256)
      (isum (fun j => rat precision (2*(k:ℤ)*B k (j+1)) (((j+1:ℕ):ℤ)*den256)) (2*k-1))

theorem prefixRow_correct (A : ℕ → ℤ) (B : ℕ → ℕ → ℤ) (k : ℕ) :
    mem precision (2*((A k:ℝ)*logGrid k +
      (k:ℝ)*(∑ j ∈ Finset.range (2*k-1), (B k (j+1):ℝ)/((j+1:ℕ):ℝ)))/(den256:ℝ))
      (prefixRow A B k) := by
  have hD : 0<(den256:ℝ) := by exact_mod_cast den256_pos
  have hl := mem_scale (p:=2*A k) (q:=den256) den256_pos (logGridFixed_correct k)
  have hr := mem_isum (S:=precision) (fun j => rat precision (2*(k:ℤ)*B k (j+1)) (((j+1:ℕ):ℤ)*den256))
    (fun j => (2*(k:ℝ)*(B k (j+1):ℝ))/(((j+1:ℕ):ℝ)*(den256:ℝ))) (2*k-1)
    (fun j hj => by
      have h := mem_rat precision (2*(k:ℤ)*B k (j+1)) (((j+1:ℕ):ℤ)*den256) (by positivity [den256_pos])
      push_cast at h ⊢
      exact h)
  have H := mem_add hl hr
  unfold prefixRow
  push_cast at H
  convert H using 1
  have he : (∑ j ∈ Finset.range (2*k-1), 2*(k:ℝ)*(B k (j+1):ℝ)/(((j+1:ℕ):ℝ)*(den256:ℝ))) =
      (2*(k:ℝ)/(den256:ℝ))*(∑ j ∈ Finset.range (2*k-1),(B k (j+1):ℝ)/((j+1:ℕ):ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by ring
  push_cast at he
  rw [he]
  push_cast
  ring
  push_cast
  rfl

/-- Grouped tail row evaluates each primitive once per numerator, not once per original pair. -/
def tailRow (A : ℕ → ℤ) (B : ℕ → ℕ → ℤ) (k : ℕ) : IV :=
  isum (fun j => sub (scale (Cached.primReduced fastPrim 1 (j+1) k) (2*A k) den256)
      (scale (Cached.primReduced fastPrim 0 (j+1) k) (2*B k (j+1)) den256)) (k-1)

theorem tailRow_correct (A : ℕ → ℤ) (B : ℕ → ℕ → ℤ) (k : ℕ) (hk : 0<k) :
    mem precision ((2/(den256:ℝ))*(∑ j ∈ Finset.range (k-1),
      ((A k:ℝ)*momentPrimitive 1 60 (((j+1:ℕ):ℝ)/k) -
       (B k (j+1):ℝ)*momentPrimitive 0 60 (((j+1:ℕ):ℝ)/k)))) (tailRow A B k) := by
  unfold tailRow
  have hD : 0<(den256:ℝ) := by exact_mod_cast den256_pos
  rw [Finset.mul_sum]
  apply mem_isum
  intro j hj
  have h1 := mem_scale (p:=2*A k) (q:=den256) den256_pos
    (Cached.primReduced_correct fastPrim fastPrim_correct 1 (j+1) k hk)
  have h0 := mem_scale (p:=2*B k (j+1)) (q:=den256) den256_pos
    (Cached.primReduced_correct fastPrim fastPrim_correct 0 (j+1) k hk)
  have H := mem_sub h1 h0
  push_cast at H ⊢
  convert H using 1
  ring

def groupedEndpointFixed (PC E2 E1 E0 : ℤ) : IV :=
  add (rat precision PC (2*den256))
    (add (sub (scale (fastPrim 2 1 1) E2 den256)
       (scale (fastPrim 1 1 1) E1 den256)) (scale (fastPrim 0 1 1) E0 den256))

theorem groupedEndpointFixed_correct (PC E2 E1 E0 : ℤ) :
    mem precision (((PC:ℝ)/2 + (E2:ℝ)*momentPrimitive 2 60 1 -
       (E1:ℝ)*momentPrimitive 1 60 1 + (E0:ℝ)*momentPrimitive 0 60 1)/(den256:ℝ))
       (groupedEndpointFixed PC E2 E1 E0) := by
  have hpc := mem_rat precision PC (2*den256) (by positivity [den256_pos])
  have h2 := mem_scale (p:=E2) (q:=den256) den256_pos (fastPrim_correct 2 1 1 (by decide))
  have h1 := mem_scale (p:=E1) (q:=den256) den256_pos (fastPrim_correct 1 1 1 (by decide))
  have h0 := mem_scale (p:=E0) (q:=den256) den256_pos (fastPrim_correct 0 1 1 (by decide))
  have H := mem_add hpc (mem_add (mem_sub h2 h1) h0)
  unfold groupedEndpointFixed
  push_cast at H
  norm_num only [one_div,div_one] at H
  convert H using 1
  ring

def groupedFixed (A : ℕ → ℤ) (B : ℕ → ℕ → ℤ) (PC E2 E1 E0 : ℤ) : IV :=
  add (groupedEndpointFixed PC E2 E1 E0)
      (isum (fun k => add (prefixRow A B (k+1)) (tailRow A B (k+1))) 256)

theorem groupedFixed_correct :
    mem precision (ATK.OmegaGramRho.quad (approxG 256) historicalC)
      (groupedFixed grid1Int grid0Int prefixConstInt end2Int end1Int end0Int) := by
  rw [original_quad_final_grouped]
  unfold finalPrefixNumerator groupedTailNumerator groupedFixed
  have hE := groupedEndpointFixed_correct prefixConstInt end2Int end1Int end0Int
  have hR := mem_isum (S:=precision)
    (fun k => add (prefixRow grid1Int grid0Int (k+1)) (tailRow grid1Int grid0Int (k+1)))
    (fun k => (2*((grid1Int (k+1):ℝ)*logGrid (k+1) +
      ((k+1:ℕ):ℝ)*(∑ j ∈ Finset.range (2*(k+1)-1), (grid0Int (k+1) (j+1):ℝ)/((j+1:ℕ):ℝ)))/(den256:ℝ)) +
      ((2/(den256:ℝ))*(∑ j ∈ Finset.range k,
      ((grid1Int (k+1):ℝ)*momentPrimitive 1 60 (((j+1:ℕ):ℝ)/((k+1:ℕ):ℝ)) -
       (grid0Int (k+1) (j+1):ℝ)*momentPrimitive 0 60 (((j+1:ℕ):ℝ)/((k+1:ℕ):ℝ))))))
    256 (fun k hk => by
      have a := prefixRow_correct grid1Int grid0Int (k+1)
      have b := tailRow_correct grid1Int grid0Int (k+1) (by omega)
      simpa only [Nat.add_sub_cancel] using mem_add a b)
  have H := mem_add hE hR
  convert H using 1
  have hden : (den256:ℝ)=10^8*(L256:ℝ) := by norm_num [den256]
  rw [←hden]
  simp_rw [Finset.sum_add_distrib]
  have hp :
    (∑ k ∈ Finset.range 256, 2*((grid1Int (k+1):ℝ)*logGrid (k+1) +
      ((k+1:ℕ):ℝ)*(∑ j ∈ Finset.range (2*(k+1)-1), (grid0Int (k+1) (j+1):ℝ)/((j+1:ℕ):ℝ)))/(den256:ℝ)) =
      (2/(den256:ℝ))*(∑ k ∈ Finset.range 256, ((grid1Int (k+1):ℝ)*logGrid (k+1) +
      ((k+1:ℕ):ℝ)*(∑ j ∈ Finset.range (2*(k+1)-1), (grid0Int (k+1) (j+1):ℝ)/((j+1:ℕ):ℝ)))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by ring
  simp_rw [Finset.sum_add_distrib] at hp
  rw [hp,←Finset.mul_sum]
  ring

theorem certD256_of_grouped_integer
    (h : (groupedFixed grid1Int grid0Int prefixConstInt end2Int end1Int end0Int).hi ≤
      991745306206800000000000000000) : ATK.ProdutorO1.CertD256 := by
  apply ATK.D256Tail.certD256_of_quad
  have H := groupedFixed_correct.2
  have h' : ((groupedFixed grid1Int grid0Int prefixConstInt end2Int end1Int end0Int).hi:ℝ) ≤
      991745306206800000000000000000 := by exact_mod_cast h
  unfold precision at H
  norm_num at H
  linarith

#print axioms groupedFixed_correct
#print axioms certD256_of_grouped_integer
end ATK.D256Tail.Scaled

import ATK.D256Tail.FiberShortWeights
open Finset MeasureTheory intervalIntegral
namespace ATK.D256Tail

def sumW (f : ℕ → ℕ → ℤ) : ℤ :=
  ∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256, shortWInt (h+1) (k+1)*f (h+1) (k+1)

def end2Int : ℤ := sumW (fun h k => (h*k:ℕ))
def end1Int : ℤ := sumW (fun h k => Scaled.JC h k (h*k-1))
def end0Int : ℤ := sumW (fun h k => Scaled.JD h k (h*k-1))

def grid1Int (k : ℕ) : ℤ :=
  ∑ h ∈ Finset.range 256, shortWInt (h+1) k*(h+1:ℕ)
def grid0Int (k a : ℕ) : ℤ :=
  ∑ h ∈ Finset.range 256, shortWInt (h+1) k*((h+1)*a/k:ℕ)

noncomputable def groupedTailNumerator : ℝ :=
    (end2Int:ℝ)*momentPrimitive 2 60 1 -
    (end1Int:ℝ)*momentPrimitive 1 60 1 +
    (end0Int:ℝ)*momentPrimitive 0 60 1 +
    2*(∑ k ∈ Finset.range 256, ∑ j ∈ Finset.range k,
      ((grid1Int (k+1):ℝ)*momentPrimitive 1 60 (((j+1:ℕ):ℝ)/((k+1:ℕ):ℝ)) -
       (grid0Int (k+1) (j+1):ℝ)*momentPrimitive 0 60 (((j+1:ℕ):ℝ)/((k+1:ℕ):ℝ))))

noncomputable def groupedPrefixNumerator : ℝ :=
    ∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
      (shortWInt (h+1) (k+1):ℝ)*
        (∫ u in (0:ℝ)..2,profile (h+1) (k+1) ((h+1)*(k+1)) u/u^2)

theorem weighted_separatedTail_grouped :
    (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
      (shortWInt (h+1) (k+1):ℝ)*separatedTail (h+1) (k+1) ((h+1)*(k+1)) 60) =
      groupedTailNumerator := by
  let Z (h k : ℕ) : ℝ := (shortWInt h k:ℝ)
  let F := momentPrimitive 1 60
  let G := momentPrimitive 0 60
  have he (h k : ℕ) (hh : 0<h) (hk : 0<k) :
      Z h k*separatedTail h k (h*k) 60 =
        Z h k*(((h:ℝ)*k)*momentPrimitive 2 60 1 -
        jumpC h k (h*k-1)*F 1 + jumpD h k (h*k-1)*G 1 +
        (oneGrid h k F G + oneGrid k h F G)) := by
    by_cases hc : Nat.Coprime h k
    · rw [separatedTail_coprime_grid h k hh hk hc]
      dsimp [F,G]; ring
    · simp [Z,shortWInt_zero_of_not_coprime h k hc]
  have hsum :
      (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
      Z (h+1) (k+1)*separatedTail (h+1) (k+1) ((h+1)*(k+1)) 60) =
      ∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
        Z (h+1) (k+1)*(((((h+1:ℕ):ℝ)*((k+1:ℕ):ℝ)))*momentPrimitive 2 60 1 -
        jumpC (h+1) (k+1) ((h+1)*(k+1)-1)*F 1 +
        jumpD (h+1) (k+1) ((h+1)*(k+1)-1)*G 1 +
        (oneGrid (h+1) (k+1) F G + oneGrid (k+1) (h+1) F G)) := by
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro k hk
    exact he (h+1) (k+1) (by omega) (by omega)
  have hgrid := twoGrid_group_symmetric 256 Z F G (fun h k => by simp only [Z,shortWInt_symm h k])
  change (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
      Z (h+1) (k+1)*separatedTail (h+1) (k+1) ((h+1)*(k+1)) 60)=_
  rw [hsum]
  have hdist :
    (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
        Z (h+1) (k+1)*(((((h+1:ℕ):ℝ)*((k+1:ℕ):ℝ)))*momentPrimitive 2 60 1 -
        jumpC (h+1) (k+1) ((h+1)*(k+1)-1)*F 1 +
        jumpD (h+1) (k+1) ((h+1)*(k+1)-1)*G 1 +
        (oneGrid (h+1) (k+1) F G + oneGrid (k+1) (h+1) F G))) =
     ∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
        (Z (h+1) (k+1)*(((h+1:ℕ):ℝ)*((k+1:ℕ):ℝ))*momentPrimitive 2 60 1 -
        Z (h+1) (k+1)*jumpC (h+1) (k+1) ((h+1)*(k+1)-1)*F 1 +
        Z (h+1) (k+1)*jumpD (h+1) (k+1) ((h+1)*(k+1)-1)*G 1 +
        Z (h+1) (k+1)*(oneGrid (h+1) (k+1) F G + oneGrid (k+1) (h+1) F G)) := by
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hdist]
  simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  -- explicit equalities for endpoint coefficients
  have h2 : (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
      Z (h+1) (k+1)*(((h+1:ℕ):ℝ)*((k+1:ℕ):ℝ))*momentPrimitive 2 60 1) =
      (end2Int:ℝ)*momentPrimitive 2 60 1 := by
    unfold end2Int sumW Z
    push_cast
    simp_rw [Finset.sum_mul]
  have h1 : (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
      Z (h+1) (k+1)*jumpC (h+1) (k+1) ((h+1)*(k+1)-1)*F 1) =
      (end1Int:ℝ)*F 1 := by
    unfold end1Int sumW Z
    push_cast
    simp_rw [Scaled.JC_cast,Finset.sum_mul]
  have h0 : (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
      Z (h+1) (k+1)*jumpD (h+1) (k+1) ((h+1)*(k+1)-1)*G 1) =
      (end0Int:ℝ)*G 1 := by
    unfold end0Int sumW Z
    push_cast
    simp_rw [Scaled.JD_cast,Finset.sum_mul]
  rw [h2,h1,h0,hgrid]
  unfold groupedTailNumerator grid1Int grid0Int
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Z,F,G]

theorem original_quad_grouped :
    ATK.OmegaGramRho.quad (approxG 256) historicalC =
       (groupedPrefixNumerator+groupedTailNumerator)/(10^8*(L256:ℝ)) := by
  rw [original_quad_short_fiber]
  unfold gramNumerator groupedPrefixNumerator
  have hsplit :
    (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256, (shortWInt (h+1) (k+1):ℝ) *
      ((∫ u in (0:ℝ)..2,profile (h+1) (k+1) ((h+1)*(k+1)) u/u^2)+
        separatedTail (h+1) (k+1) ((h+1)*(k+1)) 60)) =
      ∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
        ((shortWInt (h+1) (k+1):ℝ)*(∫ u in (0:ℝ)..2,profile (h+1) (k+1) ((h+1)*(k+1)) u/u^2)+
        (shortWInt (h+1) (k+1):ℝ)*separatedTail (h+1) (k+1) ((h+1)*(k+1)) 60) := by
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hsplit]
  simp_rw [Finset.sum_add_distrib]
  rw [weighted_separatedTail_grouped]

#print axioms weighted_separatedTail_grouped
#print axioms original_quad_grouped
end ATK.D256Tail

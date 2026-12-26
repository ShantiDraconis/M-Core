import ATK.D256Tail.FiberFastWeights
open Finset
namespace ATK.D256Tail

def dLimit (q : Pair256) : ℕ := min (256/origH q) (256/origK q)

theorem validD_iff_range (q : Pair256) (d : ℕ) :
    validD q (d+1) ↔ d<dLimit q := by
  unfold validD dLimit
  rw [lt_min_iff]
  have h : d+1≤256/origH q ↔ (d+1)*origH q≤256 := Nat.le_div_iff_mul_le (origH_pos q)
  have k : d+1≤256/origK q ↔ (d+1)*origK q≤256 := Nat.le_div_iff_mul_le (origK_pos q)
  omega

theorem dLimit_le (q : Pair256) : dLimit q≤256 :=
    (min_le_left _ _).trans (Nat.div_le_self _ _)

theorem fiberWeightInt_short (q : Pair256) (hc : Nat.Coprime (origH q) (origK q)) :
    fiberWeightInt q = ∑ d ∈ Finset.range (dLimit q), dTerm q (d+1) := by
  rw [fiberWeightInt_fast q hc]
  symm
  apply Finset.sum_subset (Finset.range_mono (dLimit_le q))
  intro d hd hnd
  unfold dTerm
  rw [dif_neg]
  intro h
  exact hnd (Finset.mem_range.mpr ((validD_iff_range q d).1 h))

def shortWInt (h k : ℕ) : ℤ :=
  if hh : 0<h ∧ h≤256 then
    if hk : 0<k ∧ k≤256 then
      if hc : Nat.Coprime h k then
        let q : Pair256 := (⟨h-1,by omega⟩,⟨k-1,by omega⟩)
        ∑ d ∈ Finset.range (dLimit q), dTerm q (d+1)
      else 0
    else 0
  else 0

theorem shortWInt_eq (h k : ℕ) : shortWInt h k=WInt h k := by
  by_cases hh : 0<h ∧ h≤256
  · by_cases hk : 0<k ∧ k≤256
    · by_cases hc : Nat.Coprime h k
      · unfold shortWInt WInt
        rw [dif_pos hh,dif_pos hk,dif_pos hh,dif_pos hk,dif_pos hc]
        symm
        apply fiberWeightInt_short
        unfold origH origK
        simp only
        rwa [Nat.sub_add_cancel hh.1,Nat.sub_add_cancel hk.1]
      · rw [WInt_zero_of_not_coprime h k hc]
        simp [shortWInt,hh,hk,hc]
    · simp [shortWInt,WInt,hh,hk]
  · simp [shortWInt,WInt,hh]

theorem shortWInt_symm (h k : ℕ) : shortWInt h k=shortWInt k h := by
  simp_rw [shortWInt_eq]
  exact WInt_symm h k

theorem shortWInt_zero_of_not_coprime (h k : ℕ) (hc : ¬Nat.Coprime h k) :
    shortWInt h k=0 := by rw [shortWInt_eq,WInt_zero_of_not_coprime h k hc]

theorem original_quad_short_fiber :
    ATK.OmegaGramRho.quad (approxG 256) historicalC =
      (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
          (shortWInt (h+1) (k+1):ℝ)*gramNumerator (h+1) (k+1))/(10^8*(L256:ℝ)) := by
  simpa only [shortWInt_eq] using original_quad_integer_fiber

#print axioms shortWInt_eq
#print axioms original_quad_short_fiber
end ATK.D256Tail

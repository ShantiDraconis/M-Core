import ATK.D256Tail.FiberIntegerWeights
open Finset
namespace ATK.D256Tail
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def validD (q : Pair256) (d : ℕ) : Prop :=
  0<d ∧ d*origH q≤256 ∧ d*origK q≤256
instance (q : Pair256) (d : ℕ) : Decidable (validD q d) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def pairOfD (q : Pair256) (d : ℕ) (hd : validD q d) : Pair256 :=
  (⟨d*origH q-1,by unfold validD at hd; omega⟩,
   ⟨d*origK q-1,by unfold validD at hd; omega⟩)

theorem pairOfD_H (q : Pair256) (d : ℕ) (hd : validD q d) :
    origH (pairOfD q d hd)=d*origH q := by
  exact Nat.sub_add_cancel (Nat.mul_pos hd.1 (origH_pos q))
theorem pairOfD_K (q : Pair256) (d : ℕ) (hd : validD q d) :
    origK (pairOfD q d hd)=d*origK q := by
  exact Nat.sub_add_cancel (Nat.mul_pos hd.1 (origK_pos q))

theorem pairOfD_gcd (q : Pair256) (d : ℕ) (hd : validD q d)
    (hc : Nat.Coprime (origH q) (origK q)) :
    origD (pairOfD q d hd)=d := by
  unfold origD
  rw [pairOfD_H,pairOfD_K,Nat.gcd_mul_left,hc]
  simp

theorem pairOfD_red (q : Pair256) (d : ℕ) (hd : validD q d)
    (hc : Nat.Coprime (origH q) (origK q)) :
    redIndex (pairOfD q d hd)=q := by
  have h := pairOfD_H q d hd
  have k := pairOfD_K q d hd
  have hg := pairOfD_gcd q d hd hc
  apply Prod.ext <;> apply Fin.ext
  · change redH (pairOfD q d hd)-1=q.1.val
    unfold redH
    rw [h,hg,Nat.mul_div_cancel_left _ hd.1]
    simp [origH]
  · change redK (pairOfD q d hd)-1=q.2.val
    unfold redK
    rw [k,hg,Nat.mul_div_cancel_left _ hd.1]
    simp [origK]

theorem origH_factor (p : Pair256) : origD p*redH p=origH p :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
theorem origK_factor (p : Pair256) : origD p*redK p=origK p :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

theorem origD_le (p : Pair256) : origD p≤256 :=
  (Nat.gcd_le_left _ (origH_pos p)).trans p.1.isLt

theorem validD_of_fiber (p q : Pair256) (hp : redIndex p=q) :
    validD q (origD p) := by
  refine ⟨origD_pos p,?_,?_⟩
  · rw [←hp,redIndex_H,origH_factor]
    exact p.1.isLt
  · rw [←hp,redIndex_K,origK_factor]
    exact p.2.isLt

theorem pairOfD_of_fiber (p q : Pair256) (hp : redIndex p=q) :
    pairOfD q (origD p) (validD_of_fiber p q hp)=p := by
  apply Prod.ext <;> apply Fin.ext
  · change origD p*origH q-1=p.1.val
    rw [←hp,redIndex_H,origH_factor]
    simp [origH]
  · change origD p*origK q-1=p.2.val
    rw [←hp,redIndex_K,origK_factor]
    simp [origK]

def dTerm (q : Pair256) (d : ℕ) : ℤ :=
    if hd : validD q d then origWeightInt (pairOfD q d hd) else 0

theorem fiberWeightInt_fast (q : Pair256) (hc : Nat.Coprime (origH q) (origK q)) :
    fiberWeightInt q = ∑ d ∈ Finset.range 256, dTerm q (d+1) := by
  unfold fiberWeightInt
  have he : (∑ d ∈ (Finset.range 256).filter (fun d => validD q (d+1)), dTerm q (d+1)) =
      ∑ d ∈ Finset.range 256, dTerm q (d+1) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : validD q (d+1) <;> simp [h,dTerm]
  rw [←he]
  symm
  apply Finset.sum_bij (fun d hd => pairOfD q (d+1) (Finset.mem_filter.mp hd).2)
  · intro d hd
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,pairOfD_red q (d+1) (Finset.mem_filter.mp hd).2 hc⟩
  · intro a ha b hb h
    have e := congrArg origD h
    rw [pairOfD_gcd q (a+1) _ hc,pairOfD_gcd q (b+1) _ hc] at e
    omega
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    have hpos := origD_pos p
    have hle := origD_le p
    have hval := validD_of_fiber p q h
    have hd : origD p-1∈(Finset.range 256).filter (fun d=>validD q (d+1)) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel hpos]⟩
    refine ⟨origD p-1,hd,?_⟩
    have ee : origD p-1+1=origD p := Nat.sub_add_cancel hpos
    apply Prod.ext <;> apply Fin.ext
    · change (origD p-1+1)*origH q-1=p.1.val
      rw [ee,←h,redIndex_H,origH_factor]
      simp [origH]
    · change (origD p-1+1)*origK q-1=p.2.val
      rw [ee,←h,redIndex_K,origK_factor]
      simp [origK]
  · intro d hd
    simp [dTerm,(Finset.mem_filter.mp hd).2]

/-- The computational gcd-fiber sum has at most 256 terms and zero terms
outside coprime pairs. It avoids filtering all 65,536 original pairs for each h,k. -/
def fastWInt (h k : ℕ) : ℤ :=
  if hh : 0<h ∧ h≤256 then
    if hk : 0<k ∧ k≤256 then
      if hc : Nat.Coprime h k then
        ∑ d ∈ Finset.range 256, dTerm (⟨h-1,by omega⟩,⟨k-1,by omega⟩) (d+1)
      else 0
    else 0
  else 0

theorem fastWInt_eq (h k : ℕ) : fastWInt h k=WInt h k := by
  by_cases hh : 0<h ∧ h≤256
  · by_cases hk : 0<k ∧ k≤256
    · by_cases hc : Nat.Coprime h k
      · unfold fastWInt WInt
        rw [dif_pos hh,dif_pos hk,dif_pos hh,dif_pos hk,dif_pos hc]
        symm
        apply fiberWeightInt_fast
        unfold origH origK
        simp only
        rwa [Nat.sub_add_cancel hh.1,Nat.sub_add_cancel hk.1]
      · rw [WInt_zero_of_not_coprime h k hc]
        simp [fastWInt,hh,hk,hc]
    · simp [fastWInt,WInt,hh,hk]
  · simp [fastWInt,WInt,hh]

theorem original_quad_fast_fiber :
    ATK.OmegaGramRho.quad (approxG 256) historicalC =
      (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
          (fastWInt (h+1) (k+1):ℝ)*gramNumerator (h+1) (k+1))/(10^8*(L256:ℝ)) := by
  simpa only [fastWInt_eq] using original_quad_integer_fiber

#print axioms fiberWeightInt_fast
#print axioms fastWInt_eq
#print axioms original_quad_fast_fiber
end ATK.D256Tail

import ATK.D256Tail.FiberShortWeights
open Finset
namespace ATK.D256Tail
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def intSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => intSum f n + f n

theorem intSum_eq (f : ℕ → ℤ) (n : ℕ) :
    intSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum,Finset.sum_range_succ,ih]

def coeffNat (i : ℕ) : ℤ := historicalInts.getD (i-1) 0
theorem coeffNat_eq (i : Fin 256) : coeffNat (i.val+1)=coeffInt i := by
  unfold coeffNat coeffInt
  simp only [Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by rw [historical_length]; exact i.isLt)]

def termFast (h k d : ℕ) : ℤ :=
  coeffNat (d*h)*coeffNat (d*k)*((L256/(d*h*k):ℕ):ℤ)

theorem termFast_eq (q : Pair256) (d : ℕ) (hd : validD q d)
    (hc : Nat.Coprime (origH q) (origK q)) :
    dTerm q d=termFast (origH q) (origK q) d := by
  unfold dTerm
  rw [dif_pos hd]
  let p := pairOfD q d hd
  have hh := pairOfD_H q d hd
  have hk := pairOfD_K q d hd
  have hL : Nat.lcm (origH q) (origK q)=origH q*origK q :=
    Nat.lcm_eq_mul_iff.mpr (Or.inr (Or.inr hc))
  have ep : Nat.lcm (origH p) (origK p)=d*origH q*origK q := by
    rw [hh,hk,Nat.lcm_mul_left,hL]
    ring
  unfold origWeightInt termFast
  change coeffInt p.1*coeffInt p.2*((L256/Nat.lcm (origH p) (origK p):ℕ):ℤ)=_
  rw [ep,←coeffNat_eq p.1,←coeffNat_eq p.2]
  change coeffNat (origH p)*coeffNat (origK p)*_=_
  rw [hh,hk]

def computeW (h k : ℕ) : ℤ :=
  if 0<h ∧ h≤256 ∧ 0<k ∧ k≤256 ∧ Nat.Coprime h k then
    intSum (fun d => termFast h k (d+1)) (min (256/h) (256/k))
  else 0

theorem computeW_eq (h k : ℕ) : computeW h k=shortWInt h k := by
  by_cases hh : 0<h ∧ h≤256
  · by_cases hk : 0<k ∧ k≤256
    · by_cases hc : Nat.Coprime h k
      · unfold computeW shortWInt
        rw [if_pos ⟨hh.1,hh.2,hk.1,hk.2,hc⟩,dif_pos hh,dif_pos hk,dif_pos hc,intSum_eq]
        let q : Pair256 := (⟨h-1,by omega⟩,⟨k-1,by omega⟩)
        have eqh : origH q=h := Nat.sub_add_cancel hh.1
        have eqk : origK q=k := Nat.sub_add_cancel hk.1
        have eql : dLimit q=min (256/h) (256/k) := by unfold dLimit; rw [eqh,eqk]
        change _= ∑ d ∈ Finset.range (dLimit q), dTerm q (d+1)
        rw [←eql]
        apply Finset.sum_congr rfl
        intro d hd
        rw [termFast_eq q (d+1) ((validD_iff_range q d).2 (Finset.mem_range.mp hd))
          (by rwa [eqh,eqk]),eqh,eqk]
      · simp [computeW,shortWInt,hh,hk,hc]
    · have H : ¬(0<h ∧ h≤256 ∧ 0<k ∧ k≤256 ∧ Nat.Coprime h k) := by
        intro H; exact hk ⟨H.2.2.1,H.2.2.2.1⟩
      unfold computeW shortWInt
      rw [if_neg H,dif_pos hh,dif_neg hk]
  · have H : ¬(0<h ∧ h≤256 ∧ 0<k ∧ k≤256 ∧ Nat.Coprime h k) := by
      intro H; exact hh ⟨H.1,H.2.1⟩
    unfold computeW shortWInt
    rw [if_neg H,dif_neg hh]

#print axioms computeW_eq
end ATK.D256Tail

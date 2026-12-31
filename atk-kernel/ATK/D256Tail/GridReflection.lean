import ATK.D256Tail.GridRowCompute
open Finset
namespace ATK.D256Tail
set_option maxHeartbeats 500000

theorem coprime_floor_reflection (h k a : ℕ) (hk : 0<k) (ha : 0<a) (hak : a<k)
    (hc : Nat.Coprime h k) :
    ((h*a/k:ℕ):ℤ)+((h*(k-a)/k:ℕ):ℤ)=(h:ℤ)-1 := by
  have hdiv : ¬k∣h*a := by
    intro H
    have H' := hc.symm.dvd_of_dvd_mul_left H
    exact (not_le_of_gt hak) (Nat.le_of_dvd ha H')
  let q := h*a/k
  let r := h*a%k
  have hr : 0<r := Nat.pos_of_ne_zero (fun H => hdiv ((Nat.dvd_iff_mod_eq_zero).2 H))
  have hrk : r<k := Nat.mod_lt _ hk
  have hqa : q*k+r=h*a := by simpa [q,r,Nat.mul_comm] using Nat.div_add_mod (h*a) k
  have hpos : 0<h := by
    by_contra! e
    have : h=0 := by omega
    exact hdiv (by simp [this])
  have hqh : q<h := (Nat.div_lt_iff_lt_mul hk).2 (by simpa only [Nat.mul_comm h k] using Nat.mul_lt_mul_of_pos_left hak hpos)
  let b := h-q-1
  have hb : b+q+1=h := by dsimp [b]; omega
  have hbmul : b*k+q*k+k=h*k := by calc
    _ = (b+q+1)*k := by ring
    _ = _ := by rw [hb]
  have htotal : h*(k-a)+h*a=h*k := by rw [←Nat.mul_add,Nat.sub_add_cancel hak.le]
  have eh : h*(k-a)=b*k+(k-r) := by omega
  have hdiv' : h*(k-a)/k=b := (Nat.div_eq_iff hk).2 ⟨by omega,by omega⟩
  rw [hdiv']
  change (q:ℤ)+(b:ℤ)=(h:ℤ)-1
  have hh : (b:ℤ)+(q:ℤ)+1=(h:ℤ) := by exact_mod_cast hb
  omega

def gridTotalInt (k : ℕ) : ℤ :=
    ∑ h ∈ Finset.range 256, shortWInt (h+1) k

theorem grid0Int_reflect (k a : ℕ) (ha : 0<a) (hak : a<k) :
    grid0Int k a+grid0Int k (k-a)=grid1Int k-gridTotalInt k := by
  unfold grid0Int grid1Int gridTotalInt
  rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  by_cases hc : Nat.Coprime (h+1) k
  · rw [←mul_add,coprime_floor_reflection (h+1) k a (by omega) ha hak hc]
    ring
  · simp [shortWInt_zero_of_not_coprime (h+1) k hc]

#print axioms grid0Int_reflect
end ATK.D256Tail

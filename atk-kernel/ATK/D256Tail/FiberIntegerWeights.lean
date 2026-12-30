import ATK.D256Tail.GcdFiberWeights
import Mathlib.Algebra.GCDMonoid.Finset
open Finset
namespace ATK.D256Tail
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact common denominator for all lcm(i,j), 1 ≤ i,j ≤256. -/
def L256 : ℕ := 16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000

theorem L256_exact : (Finset.range 256).lcm (fun n => n+1) = L256 := by decide +kernel
theorem L256_pos : 0<L256 := by decide

theorem divisor_L256 (n : ℕ) (hn : 0<n) (hn' : n≤256) : n∣L256 := by
  rw [←L256_exact]
  have h := Finset.dvd_lcm (s:=Finset.range 256) (f:=fun n : ℕ => n+1)
    (Finset.mem_range.mpr (show n-1<256 by omega))
  rwa [Nat.sub_add_cancel hn] at h

theorem lcm_dvd_L256 (p : Pair256) : Nat.lcm (origH p) (origK p)∣L256 := by
  rw [Nat.lcm_dvd_iff]
  exact ⟨divisor_L256 _ (origH_pos p) p.1.isLt,divisor_L256 _ (origK_pos p) p.2.isLt⟩

def origWeightInt (p : Pair256) : ℤ :=
   coeffInt p.1 * coeffInt p.2 * ((L256 / Nat.lcm (origH p) (origK p):ℕ):ℤ)

theorem origWeight_eq_int (p : Pair256) :
    origWeight p = (origWeightInt p:ℝ)/(10^8*(L256:ℝ)) := by
  let m := Nat.lcm (origH p) (origK p)
  have hm : 0 < m := Nat.lcm_pos (origH_pos p) (origK_pos p)
  have hd : L256/m*m=L256 := Nat.div_mul_cancel (lcm_dvd_L256 p)
  have hdR : ((L256/m:ℕ):ℝ)*(m:ℝ)=(L256:ℝ) := by exact_mod_cast hd
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hL : (0:ℝ)<L256 := by exact_mod_cast L256_pos
  unfold origWeight origWeightInt historicalC
  change ((coeffInt p.1:ℝ)/10000)*((coeffInt p.2:ℝ)/10000)/(m:ℝ) = _
  push_cast
  change _ = (coeffInt p.1:ℝ)*(coeffInt p.2:ℝ)*((L256/m:ℕ):ℝ)/(10^8*(L256:ℝ))
  field_simp
  linear_combination -(coeffInt p.1:ℝ)*(coeffInt p.2:ℝ)*10^8*hdR

def fiberWeightInt (q : Pair256) : ℤ :=
  ∑ p ∈ (Finset.univ : Finset Pair256).filter (fun p => redIndex p=q), origWeightInt p

theorem fiberWeight_eq_int (q : Pair256) :
    fiberWeight q=(fiberWeightInt q:ℝ)/(10^8*(L256:ℝ)) := by
  unfold fiberWeight fiberWeightInt
  simp_rw [origWeight_eq_int]
  rw [←Finset.sum_div]
  push_cast
  congr 1

def WInt (h k : ℕ) : ℤ :=
  if hh : 0<h ∧ h≤256 then
    if hk : 0<k ∧ k≤256 then fiberWeightInt (⟨h-1,by omega⟩,⟨k-1,by omega⟩) else 0
  else 0

theorem W_eq_int (h k : ℕ) : W h k=(WInt h k:ℝ)/(10^8*(L256:ℝ)) := by
  unfold W WInt
  split
  next hh =>
    split
    next hk => exact fiberWeight_eq_int _
    next hk => simp only [Int.cast_zero,zero_div]
  next hh => simp only [Int.cast_zero,zero_div]

theorem WInt_symm (h k : ℕ) : WInt h k=WInt k h := by
  have hL : (0:ℝ)<L256 := by exact_mod_cast L256_pos
  have h := W_symm h k
  rw [W_eq_int,W_eq_int] at h
  have H := (div_left_inj' (show (10^8:ℝ)*L256≠0 by positivity)).mp h
  exact_mod_cast H

theorem WInt_zero_of_not_coprime (h k : ℕ) (hc : ¬Nat.Coprime h k) :
    WInt h k=0 := by
  have hL : (0:ℝ)<L256 := by exact_mod_cast L256_pos
  have h := W_zero_of_not_coprime h k hc
  rw [W_eq_int,div_eq_zero_iff] at h
  exact_mod_cast h.resolve_right (by positivity)

theorem original_quad_integer_fiber :
    ATK.OmegaGramRho.quad (approxG 256) historicalC =
      (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
          (WInt (h+1) (k+1):ℝ)*gramNumerator (h+1) (k+1))/(10^8*(L256:ℝ)) := by
  rw [original_quad_fiber]
  simp_rw [W_eq_int,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro k hk
  ring

#print axioms L256_exact
#print axioms WInt_symm
#print axioms WInt_zero_of_not_coprime
#print axioms original_quad_integer_fiber
end ATK.D256Tail

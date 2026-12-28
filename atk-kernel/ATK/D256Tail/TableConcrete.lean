import ATK.D256Tail.TableReplay
open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail.Scaled
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def zetaZero : IV := ⟨644934066848226436467000000000,644934066848226436484000000000⟩

theorem zetaZero_correct : mem precision (ztail 0) zetaZero := by
  rw [ztail_basel]
  have hL := Real.pi_gt_d20
  have hU := Real.pi_lt_d20
  have hLp : (3.14159265358979323846:ℝ) ≤ Real.pi := hL.le
  have hUp : Real.pi ≤ (3.14159265358979323847:ℝ) := hU.le
  have hL2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.14159265358979323846) hLp 2
  have hU2 := pow_le_pow_left₀ Real.pi_pos.le hUp 2
  unfold mem precision zetaZero
  norm_num at *
  constructor <;> linarith

def zetaCut (j : ℕ) : ℕ :=
  [1, 32768, 2048, 512, 256, 128, 64, 32, 32, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2].getD j 2

theorem zetaCut_pos (j : ℕ) : 1≤zetaCut j := by
  by_cases h : j<60
  · interval_cases j <;> decide
  · unfold zetaCut
    rw [List.getD_eq_default]
    · decide
    · simpa using Nat.le_of_not_gt h

def zetaFixed (j : ℕ) : IV :=
  if j=0 then zetaZero else zetaFixedAt j (zetaCut j)

theorem zetaFixed_correct (j : ℕ) : mem precision (ztail j) (zetaFixed j) := by
  unfold zetaFixed
  split
  · subst j
    exact zetaZero_correct
  · exact zetaFixedAt_correct j _ (zetaCut_pos j)

-- exact interval polynomial coefficients for each of the three primitives
def coefFixed (e j : ℕ) : IV :=
  scale (zetaFixed j) ((-1:ℤ)^j*((j:ℤ)+1)) ((j:ℤ)+e+1)

theorem coefFixed_correct (e j : ℕ) :
    mem precision (zcoef j/((j:ℝ)+e+1)) (coefFixed e j) := by
  have h := mem_scale (p:=(-1:ℤ)^j*((j:ℤ)+1)) (q:=(j:ℤ)+e+1) (by positivity) (zetaFixed_correct j)
  unfold coefFixed zcoef
  convert h using 1
  push_cast
  ring

def primFixed (e a b : ℕ) : IV :=
  scale (horner (coefFixed e) a b 60 0) ((a:ℤ)^(e+1)) ((b:ℤ)^(e+1))

theorem primFixed_correct (e a b : ℕ) (hb : 0<b) :
    mem precision (momentPrimitive e 60 ((a:ℝ)/b)) (primFixed e a b) := by
  have h := mem_momentPrimitive (S:=precision) (a:=(a:ℤ)) (b:=(b:ℤ)) (by exact_mod_cast hb) e 60
    (coefFixed e) (fun j _ => coefFixed_correct e j)
  push_cast at h
  exact h

#print axioms zetaFixed_correct
#print axioms primFixed_correct
end ATK.D256Tail.Scaled

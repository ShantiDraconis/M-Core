import ATK.D256Tail.MomentTaylorBudget
open Finset Set
namespace ATK.D256Tail

noncomputable def shiftedCoeff (e l : ℕ) (v : ℝ) : ℝ :=
    ∑ j ∈ Finset.range 60, (zcoef j/((j:ℝ)+e+1))*v^(j+e+1-l)*(Nat.choose (j+e+1) l:ℝ)

theorem momentTaylor_regroup (e : ℕ) (v d : ℝ) :
    momentTaylor e v d =
      ∑ l ∈ Finset.range 11, shiftedCoeff e l v*d^l := by
  unfold momentTaylor shiftedCoeff shiftTerm
  have hf (j : ℕ) :
    (∑ l ∈ (Finset.range (j+e+2)).filter (fun l => l<11),
      d^l*v^(j+e+1-l)*(Nat.choose (j+e+1) l:ℝ)) =
    ∑ l ∈ Finset.range 11, d^l*v^(j+e+1-l)*(Nat.choose (j+e+1) l:ℝ) := by
    apply Finset.sum_subset
    · intro l hl
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
    · intro l hl hnot
      have hlt : j+e+1<l := by
        by_contra! h
        apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mp hl⟩
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  simp_rw [hf,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro j hj
  ring

namespace Scaled
def shiftedCoeffFixed (e l a b : ℕ) : IV :=
    isum (fun j => scale (coefLookup e j)
      ((Nat.choose (j+e+1) l:ℤ)*(a:ℤ)^(j+e+1-l)) ((b:ℤ)^(j+e+1-l))) 60

theorem shiftedCoeffFixed_correct (e l a b : ℕ) (hb : 0<b) :
    mem precision (shiftedCoeff e l ((a:ℝ)/b)) (shiftedCoeffFixed e l a b) := by
  unfold shiftedCoeff shiftedCoeffFixed
  apply mem_isum
  intro j hj
  have h := mem_scale (p:=(Nat.choose (j+e+1) l:ℤ)*(a:ℤ)^(j+e+1-l))
      (q:=(b:ℤ)^(j+e+1-l)) (by positivity) (coefLookup_correct e j)
  push_cast at h
  rw [div_pow]
  convert h using 1
  ring

def localTaylorFixed (e v a b : ℕ) : IV :=
  -- v/32 basepoint, a/b is the residual
  horner (fun l => shiftedCoeffFixed e l v 32) a b 11 0

theorem localTaylorFixed_correct (e v a b : ℕ) (hb : 0<b) :
    mem precision (momentTaylor e ((v:ℝ)/32) ((a:ℝ)/b)) (localTaylorFixed e v a b) := by
  rw [momentTaylor_regroup]
  unfold localTaylorFixed
  have h := mem_horner (S:=precision) (a:=(a:ℤ)) (b:=(b:ℤ)) (by exact_mod_cast hb)
    (fun l => shiftedCoeffFixed e l v 32) (fun l => shiftedCoeff e l ((v:ℝ)/32)) 11 0
    (fun i hi => shiftedCoeffFixed_correct e (0+i) v 32 (by decide))
  push_cast at h
  simpa only [Nat.zero_add] using h

def widen (a : IV) (r : ℤ) : IV := ⟨a.lo-r,a.hi+r⟩
theorem mem_widenTaylor {x y : ℝ} {a : IV}
    (h : mem precision x a) (hxy : |y-x| ≤ (4:ℝ)/10^16) :
    mem precision y (widen a 400000000000000) := by
  rw [abs_le] at hxy
  have hp : (0:ℝ) ≤ precision := by exact_mod_cast precision_pos.le
  have h1 := mul_le_mul_of_nonneg_right hxy.1 hp
  have h2 := mul_le_mul_of_nonneg_right hxy.2 hp
  unfold mem widen at *
  push_cast
  unfold precision at *
  norm_num at *
  constructor <;> linarith [h.1,h.2]

/-- Only a small shifted-coefficient cache is needed; each remaining
rational argument uses 11 Horner steps rather than 60. -/
def taylorCached (C : ℕ → ℕ → ℕ → IV) (e a b : ℕ) : IV :=
  let v := 32*a/b
  let r := (32*a)%b
  widen (horner (fun l => C e v l) r (32*b) 11 0) 400000000000000

theorem taylorCached_correct (C : ℕ → ℕ → ℕ → IV)
    (hC : ∀ e v l : ℕ, mem precision (shiftedCoeff e l ((v:ℝ)/32)) (C e v l))
    (e a b : ℕ) (he : e≤2) (hb : 0<b) (hab : a≤b) :
    mem precision (momentPrimitive e 60 ((a:ℝ)/b)) (taylorCached C e a b) := by
  let v := 32*a/b
  let r := (32*a)%b
  have hv : v≤32 := Nat.div_le_of_le_mul (by omega)
  have hr : r<b := Nat.mod_lt _ hb
  have heq : b*v+r=32*a := by
    dsimp [v,r]
    simpa [Nat.add_comm] using Nat.mod_add_div (32*a) b
  have hbr : (0:ℝ)<b := by exact_mod_cast hb
  have hvr : (v:ℝ)≤32 := by exact_mod_cast hv
  have hrr : (r:ℝ)<b := by exact_mod_cast hr
  have heqr : (b:ℝ)*v+r=32*(a:ℝ) := by exact_mod_cast heq
  have hu : ((a:ℝ)/b)=(v:ℝ)/32+(r:ℝ)/(32*b) := by
    field_simp
    linarith
  have hE := momentTaylor_error e (v:=(v:ℝ)/32) (d:=(r:ℝ)/(32*b))
    (by positivity) (by linarith) (by positivity) (by
       rw [div_le_div_iff₀ (by positivity : 0<32*(b:ℝ)) (by norm_num : (0:ℝ)<32)]
       linarith)
  have hnum : (momentTaylorError e:ℝ)≤4/10^16 := by
    have hr : momentTaylorError e ≤ (4:ℚ)/10^16 := momentTaylorError_numeric ⟨e,by omega⟩
    have hcast : (((4:ℚ)/10^16:ℚ):ℝ)=(4:ℝ)/10^16 := by norm_num
    rw [←hcast]
    exact Rat.cast_le.mpr hr
  have hE' : |momentPrimitive e 60 ((a:ℝ)/b)-momentTaylor e ((v:ℝ)/32) ((r:ℝ)/(32*b))|≤4/10^16 := by
    rw [hu]
    exact hE.trans hnum
  have h := mem_horner (S:=precision) (a:=(r:ℤ)) (b:=((32*b:ℕ):ℤ)) (by positivity)
      (fun l => C e v l) (fun l => shiftedCoeff e l ((v:ℝ)/32)) 11 0 (fun i hi => hC e v (0+i))
  push_cast at h
  simp only [Nat.zero_add] at h
  rw [←momentTaylor_regroup] at h
  unfold taylorCached
  exact mem_widenTaylor h hE'

#print axioms taylorCached_correct
#print axioms momentTaylor_regroup
#print axioms shiftedCoeffFixed_correct
#print axioms localTaylorFixed_correct
end Scaled
end ATK.D256Tail

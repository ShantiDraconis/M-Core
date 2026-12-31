import ATK.ParametricCore

namespace ATK.ParametricCore
namespace IntersectionRelations

variable {K : Type*} [Field K] [CharZero K]

/-- K02 and K03 share xi=0. K02 and K10 also share omega=1.
The original domain requires omega ≠ 0. -/
def interactions (x w : K) : Fin 11 → K :=
  ![x-1,x*(w-1),x,x*w-1,x-2,w-x,x+1-x*w,(x+1)*w-x,x*w-x+1,x*(w-1)*(w+1),(x-1)*w-x]

def Intersects (x w : K) : Prop :=
  ∃ i j : Fin 11,i≠j ∧ interactions x w i=0 ∧ interactions x w j=0

theorem line_x_zero (w : K) : Intersects 0 w := by
  exact ⟨1,2,by decide,by simp [interactions],by simp [interactions]⟩

theorem line_w_one (x : K) : Intersects x 1 := by
  exact ⟨1,9,by decide,by simp [interactions],by simp [interactions]⟩

def coeffA (x : K) : Fin 9 → K := ![0,x,0,1,x,x+1,x,1,x-1]
def coeffB (x : K) : Fin 9 → K := ![x-1,-1,x-2,-x,-x-1,-x,1-x,1,-x]

def Reduced (x w : K) (i : Fin 9) : Prop := coeffA x i*w+coeffB x i=0

def liftIndex : Fin 9 → Fin 11 := ![0,3,4,5,6,7,8,9,10]

theorem reduceAway (x w : K) (hx : x≠0) (hw : w≠1) (i : Fin 11)
    (hi : interactions x w i=0) :
    ∃ r : Fin 9,liftIndex r=i ∧ Reduced x w r := by
  fin_cases i
  · exact ⟨0,by decide,by simpa [interactions,Reduced,coeffA,coeffB] using hi⟩
  · exfalso
    exact (mul_ne_zero hx (sub_ne_zero.mpr hw)) (by simpa [interactions] using hi)
  · exact False.elim (hx (by simpa [interactions] using hi))
  · refine ⟨1,by decide,?_⟩
    simp [interactions] at hi
    simpa [Reduced,coeffA,coeffB,sub_eq_add_neg] using hi
  · exact ⟨2,by decide,by simpa [interactions,Reduced,coeffA,coeffB] using hi⟩
  · refine ⟨3,by decide,?_⟩
    change w-x=0 at hi
    simpa [Reduced,coeffA,coeffB,sub_eq_add_neg] using hi
  · refine ⟨4,by decide,?_⟩
    change x+1-x*w=0 at hi
    change x*w+(-x-1)=0
    linear_combination -hi
  · refine ⟨5,by decide,?_⟩
    change (x+1)*w-x=0 at hi
    simpa [Reduced,coeffA,coeffB,sub_eq_add_neg] using hi
  · refine ⟨6,by decide,?_⟩
    change x*w-x+1=0 at hi
    change x*w+(1-x)=0
    linear_combination hi
  · refine ⟨7,by decide,?_⟩
    change x*(w-1)*(w+1)=0 at hi
    have hh := (mul_eq_zero.mp hi).resolve_left (mul_ne_zero hx (sub_ne_zero.mpr hw))
    simpa [Reduced,coeffA,coeffB] using hh
  · refine ⟨8,by decide,?_⟩
    change (x-1)*w-x=0 at hi
    simpa [Reduced,coeffA,coeffB,sub_eq_add_neg] using hi

theorem pair_resultant (x w : K) (i j : Fin 9)
    (hi : Reduced x w i) (hj : Reduced x w j) :
    coeffA x i*coeffB x j-coeffA x j*coeffB x i=0 := by
  unfold Reduced at hi hj
  linear_combination (coeffA x i)*hj-(coeffA x j)*hi

def eliminant (x : K) :=
  x^2*(x-1)^2*(x+1)*(2*x+1)*(2*x-1)*(x-2)*(x^2-x-1)*(x^2-x+1)

theorem pair_0_1 (x w : K) (hi : Reduced x w 0) (hj : Reduced x w 1) : eliminant x=0 := by
  have hr := pair_resultant x w 0 1 hi hj
  change (0)*(-1)-(x)*(x - 1)=0 at hr
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_0_2 (x w : K) (hi : Reduced x w 0) (hj : Reduced x w 2) : eliminant x=0 := by
  change (0:K)*w+(x-1)=0 at hi
  change (0:K)*w+(x-2)=0 at hj
  have hz : (1:K)=0 := by linear_combination hi-hj
  exact False.elim (one_ne_zero hz)

theorem pair_0_3 (x w : K) (hi : Reduced x w 0) (hj : Reduced x w 3) : eliminant x=0 := by
  have hr := pair_resultant x w 0 3 hi hj
  change (0)*(-x)-(1)*(x - 1)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_0_4 (x w : K) (hi : Reduced x w 0) (hj : Reduced x w 4) : eliminant x=0 := by
  have hr := pair_resultant x w 0 4 hi hj
  change (0)*(-x - 1)-(x)*(x - 1)=0 at hr
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_0_5 (x w : K) (hi : Reduced x w 0) (hj : Reduced x w 5) : eliminant x=0 := by
  have hr := pair_resultant x w 0 5 hi hj
  change (0)*(-x)-(x + 1)*(x - 1)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_0_6 (x w : K) (hi : Reduced x w 0) (hj : Reduced x w 6) : eliminant x=0 := by
  have hr := pair_resultant x w 0 6 hi hj
  change (0)*(1 - x)-(x)*(x - 1)=0 at hr
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_0_7 (x w : K) (hi : Reduced x w 0) (hj : Reduced x w 7) : eliminant x=0 := by
  have hr := pair_resultant x w 0 7 hi hj
  change (0)*(1)-(1)*(x - 1)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_0_8 (x w : K) (hi : Reduced x w 0) (hj : Reduced x w 8) : eliminant x=0 := by
  have hr := pair_resultant x w 0 8 hi hj
  change (0)*(-x)-(x - 1)*(x - 1)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_1_2 (x w : K) (hi : Reduced x w 1) (hj : Reduced x w 2) : eliminant x=0 := by
  have hr := pair_resultant x w 1 2 hi hj
  change (x)*(x - 2)-(0)*(-1)=0 at hr
  unfold eliminant
  linear_combination (x*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_1_3 (x w : K) (hi : Reduced x w 1) (hj : Reduced x w 3) : eliminant x=0 := by
  have hr := pair_resultant x w 1 3 hi hj
  change (x)*(-x)-(1)*(-1)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_1_4 (x w : K) (hi : Reduced x w 1) (hj : Reduced x w 4) : eliminant x=0 := by
  have hr := pair_resultant x w 1 4 hi hj
  change (x)*(-x - 1)-(x)*(-1)=0 at hr
  unfold eliminant
  linear_combination (-(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_1_5 (x w : K) (hi : Reduced x w 1) (hj : Reduced x w 5) : eliminant x=0 := by
  have hr := pair_resultant x w 1 5 hi hj
  change (x)*(-x)-(x + 1)*(-1)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x + 1))*hr

theorem pair_1_6 (x w : K) (hi : Reduced x w 1) (hj : Reduced x w 6) : eliminant x=0 := by
  have hr := pair_resultant x w 1 6 hi hj
  change (x)*(1 - x)-(x)*(-1)=0 at hr
  unfold eliminant
  linear_combination (-x*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_1_7 (x w : K) (hi : Reduced x w 1) (hj : Reduced x w 7) : eliminant x=0 := by
  have hr := pair_resultant x w 1 7 hi hj
  change (x)*(1)-(1)*(-1)=0 at hr
  unfold eliminant
  linear_combination (x^2*(x - 2)*(x - 1)^2*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_1_8 (x w : K) (hi : Reduced x w 1) (hj : Reduced x w 8) : eliminant x=0 := by
  have hr := pair_resultant x w 1 8 hi hj
  change (x)*(-x)-(x - 1)*(-1)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1))*hr

theorem pair_2_3 (x w : K) (hi : Reduced x w 2) (hj : Reduced x w 3) : eliminant x=0 := by
  have hr := pair_resultant x w 2 3 hi hj
  change (0)*(-x)-(1)*(x - 2)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_2_4 (x w : K) (hi : Reduced x w 2) (hj : Reduced x w 4) : eliminant x=0 := by
  have hr := pair_resultant x w 2 4 hi hj
  change (0)*(-x - 1)-(x)*(x - 2)=0 at hr
  unfold eliminant
  linear_combination (-x*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_2_5 (x w : K) (hi : Reduced x w 2) (hj : Reduced x w 5) : eliminant x=0 := by
  have hr := pair_resultant x w 2 5 hi hj
  change (0)*(-x)-(x + 1)*(x - 2)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 1)^2*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_2_6 (x w : K) (hi : Reduced x w 2) (hj : Reduced x w 6) : eliminant x=0 := by
  have hr := pair_resultant x w 2 6 hi hj
  change (0)*(1 - x)-(x)*(x - 2)=0 at hr
  unfold eliminant
  linear_combination (-x*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_2_7 (x w : K) (hi : Reduced x w 2) (hj : Reduced x w 7) : eliminant x=0 := by
  have hr := pair_resultant x w 2 7 hi hj
  change (0)*(1)-(1)*(x - 2)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_2_8 (x w : K) (hi : Reduced x w 2) (hj : Reduced x w 8) : eliminant x=0 := by
  have hr := pair_resultant x w 2 8 hi hj
  change (0)*(-x)-(x - 1)*(x - 2)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 1)*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_3_4 (x w : K) (hi : Reduced x w 3) (hj : Reduced x w 4) : eliminant x=0 := by
  have hr := pair_resultant x w 3 4 hi hj
  change (1)*(-x - 1)-(x)*(-x)=0 at hr
  unfold eliminant
  linear_combination (x^2*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x + 1))*hr

theorem pair_3_5 (x w : K) (hi : Reduced x w 3) (hj : Reduced x w 5) : eliminant x=0 := by
  have hr := pair_resultant x w 3 5 hi hj
  change (1)*(-x)-(x + 1)*(-x)=0 at hr
  unfold eliminant
  linear_combination ((x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_3_6 (x w : K) (hi : Reduced x w 3) (hj : Reduced x w 6) : eliminant x=0 := by
  have hr := pair_resultant x w 3 6 hi hj
  change (1)*(1 - x)-(x)*(-x)=0 at hr
  unfold eliminant
  linear_combination (x^2*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1))*hr

theorem pair_3_7 (x w : K) (hi : Reduced x w 3) (hj : Reduced x w 7) : eliminant x=0 := by
  have hr := pair_resultant x w 3 7 hi hj
  change (1)*(1)-(1)*(-x)=0 at hr
  unfold eliminant
  linear_combination (x^2*(x - 2)*(x - 1)^2*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_3_8 (x w : K) (hi : Reduced x w 3) (hj : Reduced x w 8) : eliminant x=0 := by
  have hr := pair_resultant x w 3 8 hi hj
  change (1)*(-x)-(x - 1)*(-x)=0 at hr
  unfold eliminant
  linear_combination (x*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_4_5 (x w : K) (hi : Reduced x w 4) (hj : Reduced x w 5) : eliminant x=0 := by
  have hr := pair_resultant x w 4 5 hi hj
  change (x)*(-x)-(x + 1)*(-x - 1)=0 at hr
  unfold eliminant
  linear_combination (x^2*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_4_6 (x w : K) (hi : Reduced x w 4) (hj : Reduced x w 6) : eliminant x=0 := by
  have hr := pair_resultant x w 4 6 hi hj
  change (x)*(1 - x)-(x)*(-x - 1)=0 at hr
  unfold eliminant
  linear_combination (x*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)/2)*hr

theorem pair_4_7 (x w : K) (hi : Reduced x w 4) (hj : Reduced x w 7) : eliminant x=0 := by
  have hr := pair_resultant x w 4 7 hi hj
  change (x)*(1)-(1)*(-x - 1)=0 at hr
  unfold eliminant
  linear_combination (x^2*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_4_8 (x w : K) (hi : Reduced x w 4) (hj : Reduced x w 8) : eliminant x=0 := by
  have hr := pair_resultant x w 4 8 hi hj
  change (x)*(-x)-(x - 1)*(-x - 1)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_5_6 (x w : K) (hi : Reduced x w 5) (hj : Reduced x w 6) : eliminant x=0 := by
  have hr := pair_resultant x w 5 6 hi hj
  change (x + 1)*(1 - x)-(x)*(-x)=0 at hr
  unfold eliminant
  linear_combination (x^2*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_5_7 (x w : K) (hi : Reduced x w 5) (hj : Reduced x w 7) : eliminant x=0 := by
  have hr := pair_resultant x w 5 7 hi hj
  change (x + 1)*(1)-(1)*(-x)=0 at hr
  unfold eliminant
  linear_combination (x^2*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_5_8 (x w : K) (hi : Reduced x w 5) (hj : Reduced x w 8) : eliminant x=0 := by
  have hr := pair_resultant x w 5 8 hi hj
  change (x + 1)*(-x)-(x - 1)*(-x)=0 at hr
  unfold eliminant
  linear_combination (-x*(x - 2)*(x - 1)^2*(x + 1)*(2*x - 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1)/2)*hr

theorem pair_6_7 (x w : K) (hi : Reduced x w 6) (hj : Reduced x w 7) : eliminant x=0 := by
  have hr := pair_resultant x w 6 7 hi hj
  change (x)*(1)-(1)*(1 - x)=0 at hr
  unfold eliminant
  linear_combination (x^2*(x - 2)*(x - 1)^2*(x + 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_6_8 (x w : K) (hi : Reduced x w 6) (hj : Reduced x w 8) : eliminant x=0 := by
  have hr := pair_resultant x w 6 8 hi hj
  change (x)*(-x)-(x - 1)*(1 - x)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)^2*(x + 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr

theorem pair_7_8 (x w : K) (hi : Reduced x w 7) (hj : Reduced x w 8) : eliminant x=0 := by
  have hr := pair_resultant x w 7 8 hi hj
  change (1)*(-x)-(x - 1)*(1)=0 at hr
  unfold eliminant
  linear_combination (-x^2*(x - 2)*(x - 1)^2*(x + 1)*(2*x + 1)*(x^2 - x - 1)*(x^2 - x + 1))*hr
theorem reduced_pair_eliminant (x w : K) (i j : Fin 9) (hij : i<j)
    (hi : Reduced x w i) (hj : Reduced x w j) : eliminant x=0 := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals first
    | exact pair_0_1 x w hi hj
    | exact pair_0_2 x w hi hj
    | exact pair_0_3 x w hi hj
    | exact pair_0_4 x w hi hj
    | exact pair_0_5 x w hi hj
    | exact pair_0_6 x w hi hj
    | exact pair_0_7 x w hi hj
    | exact pair_0_8 x w hi hj
    | exact pair_1_2 x w hi hj
    | exact pair_1_3 x w hi hj
    | exact pair_1_4 x w hi hj
    | exact pair_1_5 x w hi hj
    | exact pair_1_6 x w hi hj
    | exact pair_1_7 x w hi hj
    | exact pair_1_8 x w hi hj
    | exact pair_2_3 x w hi hj
    | exact pair_2_4 x w hi hj
    | exact pair_2_5 x w hi hj
    | exact pair_2_6 x w hi hj
    | exact pair_2_7 x w hi hj
    | exact pair_2_8 x w hi hj
    | exact pair_3_4 x w hi hj
    | exact pair_3_5 x w hi hj
    | exact pair_3_6 x w hi hj
    | exact pair_3_7 x w hi hj
    | exact pair_3_8 x w hi hj
    | exact pair_4_5 x w hi hj
    | exact pair_4_6 x w hi hj
    | exact pair_4_7 x w hi hj
    | exact pair_4_8 x w hi hj
    | exact pair_5_6 x w hi hj
    | exact pair_5_7 x w hi hj
    | exact pair_5_8 x w hi hj
    | exact pair_6_7 x w hi hj
    | exact pair_6_8 x w hi hj
    | exact pair_7_8 x w hi hj

/-- Full union is not finite: two continuous components remain. Off both
components the first coordinate satisfies a single explicit eliminant. -/
theorem intersect_eliminant (x w : K) (h : Intersects x w) :
    x=0 ∨ w=1 ∨ eliminant x=0 := by
  by_cases hx : x=0
  · exact Or.inl hx
  by_cases hw : w=1
  · exact Or.inr (Or.inl hw)
  obtain ⟨i,j,hij,hi,hj⟩ := h
  obtain ⟨r,hr,hri⟩ := reduceAway x w hx hw i hi
  obtain ⟨s,hs,hsj⟩ := reduceAway x w hx hw j hj
  have hne : r≠s := by
    intro he
    apply hij
    rw [←hr,←hs,he]
  refine Or.inr (Or.inr ?_)
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact reduced_pair_eliminant x w r s hlt hri hsj
  · exact reduced_pair_eliminant x w s r hlt hsj hri

theorem pair_count : Nat.choose 11 2=55 := by norm_num [Nat.choose_two_right]

/-- Complex or real six-coordinate relation; these are computed functions
of the independent pair, not assigned numerical constants. -/
def sixComponents (x w : K) : Fin 6 → K :=
  ![x*w,w,(x+1)*w,x*w^2,(x-1)*w,x]

def sixResidual (v : Fin 6 → K) : Fin 4 → K :=
  ![v 0+v 1-v 2,v 0*v 1-v 3,v 0-v 1-v 4,v 0-v 1*v 5]

theorem six_residual_exact (x w : K) : sixResidual (sixComponents x w)=0 := by
  funext i
  fin_cases i <;> simp [sixResidual,sixComponents] <;> ring

theorem rational_sample_1 (w : K) (h : w= -1 ∨ w=1/2 ∨ w=2) :
    Intersects 1 w := by
  rcases h with rfl|rfl|rfl
  · exact ⟨0,9,by decide,by simp [interactions],by simp [interactions]⟩
  · exact ⟨0,7,by decide,by simp [interactions],by norm_num [interactions]⟩
  · exact ⟨0,6,by decide,by simp [interactions],by norm_num [interactions]⟩

theorem rational_sample_2 (w : K) (h : w= -1 ∨ w=1/2 ∨ w=2 ∨ w=2/3 ∨ w=3/2) :
    Intersects 2 w := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨4,9,by decide,by simp [interactions],by simp [interactions]⟩
  · exact ⟨4,3,by decide,by simp [interactions],by norm_num [interactions]⟩
  · exact ⟨4,5,by decide,by simp [interactions],by norm_num [interactions]⟩
  · exact ⟨4,7,by decide,by simp [interactions],by norm_num [interactions]⟩
  · exact ⟨4,6,by decide,by simp [interactions],by norm_num [interactions]⟩

theorem rational_sample_minus_one (x : K) (h : x= -1 ∨ x= -1/2 ∨ x=1/2) :
    Intersects x (-1) := by
  rcases h with rfl|rfl|rfl
  · exact ⟨3,9,by decide,by norm_num [interactions],by simp [interactions]⟩
  · exact ⟨6,9,by decide,by norm_num [interactions],by simp [interactions]⟩
  · exact ⟨8,9,by decide,by norm_num [interactions],by simp [interactions]⟩

theorem quadratic_sample_real (x : K) (hx : x^2-x-1=0) :
    Intersects x x ∧ Intersects x (x-1) := by
  constructor
  · refine ⟨5,6,by decide,by simp [interactions],?_⟩
    change x+1-x*x=0
    linear_combination -hx
  · refine ⟨3,7,by decide,?_,?_⟩
    · change x*(x-1)-1=0
      linear_combination hx
    · change (x+1)*(x-1)-x=0
      linear_combination hx

theorem quadratic_sample_complex (x : K) (hx : x^2-x+1=0) :
    Intersects x x ∧ Intersects x (1-x) := by
  constructor
  · refine ⟨5,8,by decide,by simp [interactions],?_⟩
    change x*x-x+1=0
    linear_combination hx
  · refine ⟨3,10,by decide,?_,?_⟩
    · change x*(1-x)-1=0
      linear_combination -hx
    · change (x-1)*(1-x)-x=0
      linear_combination -hx

#print axioms six_residual_exact
#print axioms rational_sample_1
#print axioms rational_sample_2
#print axioms rational_sample_minus_one
#print axioms quadratic_sample_real
#print axioms quadratic_sample_complex
#print axioms line_x_zero
#print axioms line_w_one
#print axioms reduceAway
#print axioms pair_resultant
#print axioms reduced_pair_eliminant
#print axioms intersect_eliminant
#print axioms pair_count
end IntersectionRelations
end ATK.ParametricCore

import sympy as s,itertools
from pathlib import Path
x=s.symbols('x')
ab=[(0,x-1),(x,-1),(0,x-2),(1,-x),(x,-x-1),(x+1,-x),(x,1-x),(1,1),(x-1,-x)]
ab=[(s.sympify(a),s.sympify(b)) for a,b in ab]
E=x**2*(x-1)**2*(x+1)*(2*x+1)*(2*x-1)*(x-2)*(x*x-x-1)*(x*x-x+1)
def lean(e):return str(e).replace('**','^')
pre='''import ATK.ParametricCore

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
    simp [Reduced,coeffA,coeffB,hi]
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

'''
body=[]
for i,j in itertools.combinations(range(9),2):
 a,b=ab[i];c,d=ab[j];r=s.factor(a*d-c*b)
 text=f'theorem pair_{i}_{j} (x w : K) (hi : Reduced x w {i}) (hj : Reduced x w {j}) : eliminant x=0 := by\n'
 if r==0:
  text+='  change (0:K)*w+(x-1)=0 at hi\n  change (0:K)*w+(x-2)=0 at hj\n  have hz : (1:K)=0 := by linear_combination hi-hj\n  exact False.elim (one_ne_zero hz)\n'
 else:
  quotient=s.factor(s.cancel(E/r))
  assert s.expand(quotient*r-E)==0
  text+=f'  have hr := pair_resultant x w {i} {j} hi hj\n  change ({lean(a)})*({lean(d)})-({lean(c)})*({lean(b)})=0 at hr\n  unfold eliminant\n  linear_combination ({lean(quotient)})*hr\n'
 body.append(text)
post='''theorem reduced_pair_eliminant (x w : K) (i j : Fin 9) (hij : i<j)
    (hi : Reduced x w i) (hj : Reduced x w j) : eliminant x=0 := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals first
'''+''.join(f'    | exact pair_{i}_{j} x w hi hj\n' for i,j in itertools.combinations(range(9),2))+'''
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

#print axioms line_x_zero
#print axioms line_w_one
#print axioms reduceAway
#print axioms pair_resultant
#print axioms reduced_pair_eliminant
#print axioms intersect_eliminant
#print axioms pair_count
end IntersectionRelations
end ATK.ParametricCore
'''
Path('generated_pair_lemmas.lean.txt').write_text('\n'.join(body))

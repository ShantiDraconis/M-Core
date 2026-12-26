import ATK.D256Tail.BreakpointTelescoped
import ATK.Cert.Intervalo

open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail

theorem gramApprox_commonFactor (d h k : ℕ) (hd : 0<d) (hh : 0<h) (hk : 0<k) :
    gramApprox (d*h) (d*k) (Nat.lcm (d*h) (d*k)) =
      (1/(d:ℝ))*gramApprox h k (Nat.lcm h k) := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hp : (0:ℝ)<(Nat.lcm h k:ℕ) := by exact_mod_cast Nat.lcm_pos hh hk
  rw [Nat.lcm_mul_left]
  have e : profile (d*h) (d*k) (d*Nat.lcm h k) = profile h k (Nat.lcm h k) := by
    funext u
    unfold profile
    push_cast
    rw [show (d:ℝ)*((Nat.lcm h k:ℕ):ℝ)*u/(d*h) = ((Nat.lcm h k:ℕ):ℝ)*u/h by field_simp,
        show (d:ℝ)*((Nat.lcm h k:ℕ):ℝ)*u/(d*k) = ((Nat.lcm h k:ℕ):ℝ)*u/k by field_simp]
  unfold gramApprox separatedTail moment
  rw [e]
  push_cast
  field_simp

theorem gramApprox_gcd_reduction (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    let d := Nat.gcd h k
    let a := h/d
    let b := k/d
    gramApprox h k (Nat.lcm h k) = (1/(d:ℝ))*gramApprox a b (a*b) := by
  dsimp only
  let d := Nat.gcd h k
  let a := h/d
  let b := k/d
  have hd : 0<d := Nat.gcd_pos_of_pos_left k hh
  have ha : 0<a := Nat.div_gcd_pos_of_pos_left k hh
  have hb : 0<b := Nat.div_gcd_pos_of_pos_right h hk
  have eh : d*a=h := Nat.mul_div_cancel' (Nat.gcd_dvd_left h k)
  have ek : d*b=k := Nat.mul_div_cancel' (Nat.gcd_dvd_right h k)
  have el : Nat.lcm a b=a*b := (Nat.lcm_eq_mul_iff).2 (Or.inr (Or.inr (Nat.gcd_div_gcd_div_gcd_of_pos_left hh)))
  rw [←el,←gramApprox_commonFactor d a b hd ha hb,eh,ek]

namespace Scaled

structure IV where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def ceilDiv (a b : ℤ) : ℤ := -((-a)/b)
def rat (S a b : ℤ) : IV := ⟨a*S/b,ceilDiv (a*S) b⟩
def add (a b : IV) : IV := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : IV) : IV := ⟨-a.hi,-a.lo⟩
def sub (a b : IV) : IV := add a (neg b)
def scale (a : IV) (p q : ℤ) : IV :=
  if 0 ≤ p then ⟨a.lo*p/q,ceilDiv (a.hi*p) q⟩
  else ⟨a.hi*p/q,ceilDiv (a.lo*p) q⟩
def mem (S : ℤ) (x : ℝ) (a : IV) : Prop :=
   (a.lo:ℝ) ≤ x*(S:ℝ) ∧ x*(S:ℝ) ≤ a.hi

theorem floor_bound (a b : ℤ) (hb : 0<b) :
    ((a/b:ℤ):ℝ) ≤ (a:ℝ)/(b:ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem ceil_bound (a b : ℤ) (hb : 0<b) :
    (a:ℝ)/(b:ℝ) ≤ (ceilDiv a b:ℝ) := by
  have e := floor_bound (-a) b hb
  push_cast at e
  rw [neg_div] at e
  unfold ceilDiv
  push_cast
  linarith

theorem mem_rat (S a b : ℤ) (hb : 0<b) :
    mem S ((a:ℝ)/b) (rat S a b) := by
  have l := floor_bound (a*S) b hb
  have u := ceil_bound (a*S) b hb
  unfold mem rat
  push_cast at l u
  convert And.intro l u using 1 <;> ring

theorem mem_add {S : ℤ} {x y : ℝ} {a b : IV} (hx : mem S x a) (hy : mem S y b) :
    mem S (x+y) (add a b) := by
  unfold mem add at *
  push_cast
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem mem_neg {S : ℤ} {x : ℝ} {a : IV} (hx : mem S x a) :
    mem S (-x) (neg a) := by
  unfold mem neg at *
  push_cast
  constructor <;> linarith [hx.1,hx.2]

theorem mem_sub {S : ℤ} {x y : ℝ} {a b : IV} (hx : mem S x a) (hy : mem S y b) :
    mem S (x-y) (sub a b) := by simpa [sub,sub_eq_add_neg] using mem_add hx (mem_neg hy)

theorem mem_scale {S p q : ℤ} {x : ℝ} {a : IV} (hq : 0<q) (hx : mem S x a) :
    mem S (x*(p:ℝ)/q) (scale a p q) := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  unfold scale mem
  split_ifs with hp
  · have hp' : (0:ℝ)≤p := by exact_mod_cast hp
    have l := floor_bound (a.lo*p) q hq
    have u := ceil_bound (a.hi*p) q hq
    push_cast at l u
    have el := mul_le_mul_of_nonneg_right hx.1 hp'
    have eu := mul_le_mul_of_nonneg_right hx.2 hp'
    constructor
    · refine l.trans ?_
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hq'.le
      linarith only [el]
    · refine le_trans ?_ u
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hq'.le
      linarith only [eu]
  · have hp' : (p:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hp)
    have l := floor_bound (a.hi*p) q hq
    have u := ceil_bound (a.lo*p) q hq
    push_cast at l u
    have el := mul_le_mul_of_nonpos_right hx.2 hp'
    have eu := mul_le_mul_of_nonpos_right hx.1 hp'
    constructor
    · refine l.trans ?_
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hq'.le
      linarith only [el]
    · refine le_trans ?_ u
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hq'.le
      linarith only [eu]

end Scaled
#print axioms gramApprox_gcd_reduction
#print axioms Scaled.mem_rat
#print axioms Scaled.mem_add
#print axioms Scaled.mem_neg
#print axioms Scaled.mem_sub
#print axioms Scaled.mem_scale
end ATK.D256Tail

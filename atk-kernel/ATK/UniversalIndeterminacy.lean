import Mathlib
import ATK.FinalRootSpec

namespace ATK.UniversalIndeterminacy

noncomputable section

def O (p t : ℝ) : ℝ := t ^ p
def Z (a t : ℝ) : ℝ := O (-a) t
def Inf (a t : ℝ) : ℝ := O a t

theorem order_mul (p q t : ℝ) (ht : 0 < t) :
    O p t * O q t = O (p+q) t := by
  unfold O
  rw [Real.rpow_add ht]

theorem order_div (p q t : ℝ) (ht : 0 < t) :
    O p t / O q t = O (p-q) t := by
  unfold O
  rw [Real.rpow_sub ht]

theorem order_pow (p q t : ℝ) (ht : 0 < t) :
    O p t ^ q = O (p*q) t := by
  unfold O
  rw [Real.rpow_mul (le_of_lt ht)]

theorem inf_zero (a b t : ℝ) (ht : 0 < t) :
    Inf a t / Z b t = O (a+b) t := by
  unfold Inf Z
  rw [order_div _ _ _ ht]
  congr 1 <;> ring

theorem zero_inf (a b t : ℝ) (ht : 0 < t) :
    Z a t / Inf b t = O (-a-b) t :=
  order_div _ _ _ ht

theorem inf_inf (a b t : ℝ) (ht : 0 < t) :
    Inf a t / Inf b t = O (a-b) t :=
  order_div _ _ _ ht

theorem zero_zero (a b t : ℝ) (ht : 0 < t) :
    Z a t / Z b t = O (b-a) t := by
  unfold Z
  rw [order_div _ _ _ ht]
  congr 1 <;> ring

theorem zero_mul_inf (a b t : ℝ) (ht : 0 < t) :
    Z a t * Inf b t = O (b-a) t := by
  unfold Z Inf
  rw [order_mul _ _ _ ht]
  congr 1 <;> ring

theorem zero_mul_zero (a b t : ℝ) (ht : 0 < t) :
    Z a t * Z b t = O (-a-b) t := by
  unfold Z
  rw [order_mul _ _ _ ht]
  congr 1 <;> ring

theorem inf_mul_inf (a b t : ℝ) (ht : 0 < t) :
    Inf a t * Inf b t = O (a+b) t :=
  order_mul _ _ _ ht

theorem power_log (f g : ℝ) (hf : 0 < f) :
    f ^ g = Real.exp (g * Real.log f) := by
  rw [Real.rpow_def_of_pos hf, mul_comm]

theorem quotient_log (f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    f/g = Real.exp (Real.log f - Real.log g) := by
  rw [Real.exp_sub, Real.exp_log hf, Real.exp_log hg]

theorem product_log (f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    f*g = Real.exp (Real.log f + Real.log g) := by
  rw [Real.exp_add, Real.exp_log hf, Real.exp_log hg]

theorem cancellation_log (f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    f-g = g * (Real.exp (Real.log f - Real.log g)-1) := by
  rw [← quotient_log f g hf hg]
  field_simp
  <;> ring

theorem order_log (p t : ℝ) (ht : 0 < t) :
    Real.log (O p t) = p * Real.log t := by
  unfold O
  rw [Real.log_rpow ht]

theorem nested_power (p q t : ℝ) (ht : 0 < t) :
    O p t ^ O q t = Real.exp (O q t * (p * Real.log t)) := by
  rw [power_log (O p t) (O q t) (Real.rpow_pos_of_pos ht p), order_log _ _ ht]

theorem reciprocal_order (p t : ℝ) (ht : 0 < t) :
    O p t * O (-p) t = 1 := by
  rw [order_mul _ _ _ ht, add_neg_cancel]
  simp [O]

def factorialExtension (x : ℝ) : ℝ := Real.Gamma (x+1)

def capture (D : ℕ → ℝ) (n : ℕ) : ℝ := 1-D (n+1)/D n

theorem capture_step (D : ℕ → ℝ) (n : ℕ) (h : D n ≠ 0) :
    D (n+1) = D n * (1-capture D n) := by
  unfold capture
  field_simp
  <;> ring

theorem reciprocal_step (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    1/b-1/a = (a-b)/(a*b) := by
  field_simp
  <;> ring

open ATK.FinalRootSpec

def residualClosed {S : VerificationSpec}
    (D : S.Obligation → ℝ) (dim : ℕ) : Prop :=
  (∀ p, D p = 0) ∧ dim = 0

def assemble {S : VerificationSpec} (I : UniversalIndex S)
    (D : S.Obligation → ℝ) (dim : ℕ)
    (hc : S.complete) (hf : S.faithful)
    (hp : S.provenance) (he : S.empiricalValidation)
    (ho : ∀ p, I.covered p) (hd : WellFounded I.dependency)
    (sound : residualClosed D dim → ∀ p, S.statement p)
    (hz : residualClosed D dim) : FINAL_ROOT S :=
  ⟨I, hc, hf, hp, he, ho, hd, sound hz⟩

end
end ATK.UniversalIndeterminacy

#print axioms ATK.UniversalIndeterminacy.order_mul
#print axioms ATK.UniversalIndeterminacy.cancellation_log
#print axioms ATK.UniversalIndeterminacy.nested_power
#print axioms ATK.UniversalIndeterminacy.assemble

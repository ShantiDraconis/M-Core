import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.RingTheory.PowerSeries.Basic
open MvPowerSeries Finsupp
namespace ATK.FormalGroupLinearMultiplication
variable {R : Type*} [CommRing R]

/-- The degree <2 jet of Mathlib's actual formal group law is X+Y. -/
theorem trunc_two (F : FormalGroup R) :
    F.toPowerSeries.truncTotal 2 = (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) := by
  classical
  ext d
  rw [coeff_truncTotal_eq_ite,MvPolynomial.coeff_add,MvPolynomial.coeff_X,MvPolynomial.coeff_X]
  have h01 : Finsupp.single (0:Fin 2) (1:ℕ) ≠ Finsupp.single 1 1 := by
    intro he
    have hx := congrArg (fun q : Fin 2 →₀ ℕ => q 0) he
    simp at hx
  by_cases h : d.degree < 2
  · rw [if_pos h]
    have hsum : d 0 + d 1 < 2 := by
      rwa [Finsupp.degree_eq_sum,Fin.sum_univ_two] at h
    have hcases : d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
      rcases (show (d 0=0 ∧ d 1=0) ∨ (d 0=1 ∧ d 1=0) ∨ (d 0=0 ∧ d 1=1) by omega) with hh|hh|hh
      · left; ext i; fin_cases i <;> simp [hh.1,hh.2]
      · right; left; ext i; fin_cases i <;> simp [hh.1,hh.2]
      · right; right; ext i; fin_cases i <;> simp [hh.1,hh.2]
    rcases hcases with rfl|rfl|rfl
    · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,F.zero_constantCoeff]
      simp only [Finsupp.single_eq_zero,one_ne_zero,ite_false,add_zero]
    · simpa only [ite_true,Ne.symm h01,ite_false,add_zero] using F.lin_coeff_X
    · simpa only [h01,ite_false,ite_true,zero_add] using F.lin_coeff_Y
  · rw [if_neg h]
    have h0 : d ≠ Finsupp.single 0 1 := by intro he; subst d; simp at h
    have h1 : d ≠ Finsupp.single 1 1 := by intro he; subst d; simp at h
    rw [if_neg h0.symm,if_neg h1.symm,add_zero]

/-- Substitution by series with zero constant term preserves the exact linear jet,
without discarding the actual substituted power series. -/
theorem first_coeff_add (F : FormalGroup R) (f g : PowerSeries R)
    (hf : f.constantCoeff = 0) (hg : g.constantCoeff = 0) :
    PowerSeries.coeff 1 (F.toPowerSeries.subst ![f,g]) =
      PowerSeries.coeff 1 f + PowerSeries.coeff 1 g := by
  have hzero : ∀ i : Fin 2, (![f,g] i : MvPowerSeries Unit R).constantCoeff = 0 := by
    intro i; fin_cases i
    · exact hf
    · exact hg
  have hs : MvPowerSeries.HasSubst ![f,g] := hasSubst_of_constantCoeff_zero hzero
  have h := truncTotal_subst_eq_truncTotal_truncTotal_subst (f:=F.toPowerSeries) (k:=2) hzero
  rw [trunc_two] at h
  simp only [MvPolynomial.coe_add,MvPolynomial.coe_X,subst_add hs,subst_X hs,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  have he := congrArg (fun p : MvPolynomial Unit R => p.coeff (Finsupp.single () 1)) h
  simpa [coeff_truncTotal,PowerSeries.coeff] using he

noncomputable def parameter (F : FormalGroup R) : F.Point Unit :=
    ⟨PowerSeries.X,PowerSeries.HasSubst.X'⟩

theorem multiplication_constant_zero (F : FormalGroup R) (n : ℕ) :
    (n • parameter F).val.constantCoeff = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,FormalGroup.add_apply]
    apply constantCoeff_subst_eq_zero
    · apply hasSubst_of_constantCoeff_zero
      intro i; fin_cases i
      · exact ih
      · exact PowerSeries.constantCoeff_X
    · intro i; fin_cases i
      · exact ih
      · exact PowerSeries.constantCoeff_X
    · exact F.zero_constantCoeff

theorem multiplication_linear (F : FormalGroup R) (n : ℕ) :
    PowerSeries.coeff 1 ((n • parameter F).val : PowerSeries R) = (n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,FormalGroup.add_apply]
    change PowerSeries.coeff 1 (F.toPowerSeries.subst ![(n • parameter F).val,PowerSeries.X]) = _
    rw [first_coeff_add F _ _ (multiplication_constant_zero F n) PowerSeries.constantCoeff_X]
    rw [ih,PowerSeries.coeff_one_X,Nat.cast_succ]

/-- The entire tail, represented by a formal series Rn, is retained. -/
theorem multiplication_exact_tail (F : FormalGroup R) (n : ℕ) :
    ∃ r : PowerSeries R, ((n • parameter F).val : PowerSeries R) =
      PowerSeries.C (n:R) * PowerSeries.X + PowerSeries.X^2 * r := by
  have hd : (PowerSeries.X : PowerSeries R)^2 ∣
      ((n • parameter F).val : PowerSeries R) - PowerSeries.C (n:R) * PowerSeries.X := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro m hm
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
    · rw [map_sub,PowerSeries.coeff_zero_eq_constantCoeff]
      have hzero : PowerSeries.constantCoeff ((n • parameter F).val : PowerSeries R) = 0 := multiplication_constant_zero F n
      rw [hzero]
      simp
    · simp [PowerSeries.coeff_one_mul,multiplication_linear,PowerSeries.coeff_one_X]
  obtain ⟨r,hr⟩ := hd
  exact ⟨r,(sub_eq_iff_eq_add.mp hr).trans (add_comm _ _)⟩

theorem multiplication_not_constant [CharZero R] (F : FormalGroup R) {n : ℕ} (hn : 0<n) :
    ∀ c : R, ((n • parameter F).val : PowerSeries R) ≠ PowerSeries.C c := by
  intro c h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [multiplication_linear,PowerSeries.coeff_C] at hc
  simp at hc
  omega

#print axioms trunc_two
#print axioms first_coeff_add
#print axioms multiplication_constant_zero
#print axioms multiplication_linear
#print axioms multiplication_exact_tail
#print axioms multiplication_not_constant
end ATK.FormalGroupLinearMultiplication

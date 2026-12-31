import ATK.ParametricSymmetricInvariants

/-! Exact finite alternatives, with no claim that they exhaust a two-degree-
of-freedom space. Each candidate retains its factor and branch of origin. -/
namespace ATK.ParametricCore
namespace AlgebraicCandidates
open scoped BigOperators

def sumCoeff : Fin 8 → ℤ := ![1,-1,3,4,1,-1,0,3]
def productCoeff : Fin 8 → ℤ := ![-1,-1,1,-1,1,1,3,3]

def quadratic (i : Fin 8) (z : ℂ) : ℂ :=
  z^2-(sumCoeff i:ℂ)*z+(productCoeff i:ℂ)

def discriminant (i : Fin 8) : ℤ := sumCoeff i^2-4*productCoeff i

noncomputable def radical (i : Fin 8) : ℂ :=
  ![(Real.sqrt 5:ℂ),(Real.sqrt 5:ℂ),(Real.sqrt 5:ℂ),2*(Real.sqrt 5:ℂ),
     (Real.sqrt 3:ℂ)*Complex.I,(Real.sqrt 3:ℂ)*Complex.I,
     2*(Real.sqrt 3:ℂ)*Complex.I,(Real.sqrt 3:ℂ)*Complex.I] i

theorem radical_square (i : Fin 8) : radical i^2=(discriminant i:ℂ) := by
  have h5 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hc5 : ((Real.sqrt 5:ℝ):ℂ)^2=5 := by exact_mod_cast h5
  have hc3 : ((Real.sqrt 3:ℝ):ℂ)^2=3 := by exact_mod_cast h3
  fin_cases i <;> simp [radical,discriminant,sumCoeff,productCoeff,mul_pow,hc5,hc3,Complex.I_sq] <;> norm_num

theorem discriminant_nonzero (i : Fin 8) : discriminant i≠0 := by
  fin_cases i <;> norm_num [discriminant,sumCoeff,productCoeff]

theorem radical_nonzero (i : Fin 8) : radical i≠0 := by
  intro h
  have hh := radical_square i
  rw [h,zero_pow (by decide)] at hh
  exact discriminant_nonzero i (Int.cast_eq_zero.mp hh.symm)

noncomputable def rootPlus (i : Fin 8) : ℂ := ((sumCoeff i:ℂ)+radical i)/2
noncomputable def rootMinus (i : Fin 8) : ℂ := ((sumCoeff i:ℂ)-radical i)/2

theorem quadratic_factor (i : Fin 8) (z : ℂ) :
    quadratic i z=(z-rootPlus i)*(z-rootMinus i) := by
  have h := radical_square i
  push_cast [discriminant] at h
  unfold quadratic rootPlus rootMinus
  linear_combination h/4

theorem quadratic_zero_iff (i : Fin 8) (z : ℂ) :
    quadratic i z=0 ↔ z=rootPlus i ∨ z=rootMinus i := by
  rw [quadratic_factor,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem branches_distinct (i : Fin 8) : rootPlus i≠rootMinus i := by
  intro h
  unfold rootPlus rootMinus at h
  apply radical_nonzero i
  linear_combination h

/-- Exact quadratic resultant: simultaneous roots force this integer
invariant to vanish. This also handles equal linear coefficients. -/
def resultant (i j : Fin 8) : ℤ :=
  (productCoeff j-productCoeff i)^2 -
    sumCoeff i*(productCoeff j-productCoeff i)*(sumCoeff j-sumCoeff i) +
    productCoeff i*(sumCoeff j-sumCoeff i)^2

theorem resultant_ne (i j : Fin 8) (h : i≠j) : resultant i j≠0 := by
  fin_cases i <;> fin_cases j <;> norm_num [resultant,sumCoeff,productCoeff] at h <;> norm_num [resultant,sumCoeff,productCoeff]

theorem common_root_resultant (i j : Fin 8) (z : ℂ) (hi : quadratic i z=0)
    (hj : quadratic j z=0) : (resultant i j:ℂ)=0 := by
  unfold quadratic at hi hj
  have hlin : (sumCoeff j - sumCoeff i:ℂ)*z =
      (productCoeff j - productCoeff i:ℂ) := by
    push_cast
    linear_combination hi-hj
  push_cast [resultant]
  rw [←hlin]
  push_cast
  linear_combination ((sumCoeff j:ℂ)-(sumCoeff i:ℂ))^2*hi

theorem quadratics_disjoint (i j : Fin 8) (h : i≠j) (z : ℂ) :
    quadratic i z=0 → quadratic j z≠0 := by
  intro hi hj
  exact resultant_ne i j h (Int.cast_eq_zero.mp (common_root_resultant i j z hi hj))

noncomputable def aggregate16 (z : ℂ) : ℂ := ∏ i : Fin 8, quadratic i z

theorem aggregate16_zero_iff (z : ℂ) :
    aggregate16 z=0 ↔ ∃ i : Fin 8,z=rootPlus i ∨ z=rootMinus i := by
  unfold aggregate16
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ,true_and,quadratic_zero_iff]

/-- 19 rational values are distinct, and none solves any of the eight
quadratics. All computations are exact rational arithmetic. -/
def rationalValue : Fin 19 → ℚ :=
  ![-3,-2,-3/2,-1,-1/2,0,1/4,1/2,2/3,8/9,1,4/3,3/2,2,3,4,9/2,6,8]

theorem rationalValue_injective : Function.Injective rationalValue := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [rationalValue] at h <;> norm_num [rationalValue]

theorem rational_quadratic_nonzero (i : Fin 8) (j : Fin 19) :
    quadratic i (rationalValue j:ℂ)≠0 := by
  fin_cases i <;> fin_cases j <;> norm_num [quadratic,sumCoeff,productCoeff,rationalValue]

noncomputable def aggregate35 (z : ℂ) : ℂ :=
  (∏ j : Fin 19, (z-(rationalValue j:ℂ)))*aggregate16 z

theorem aggregate35_zero_iff (z : ℂ) :
    aggregate35 z=0 ↔ (∃ j : Fin 19,z=(rationalValue j:ℂ)) ∨
      (∃ i : Fin 8,z=rootPlus i ∨ z=rootMinus i) := by
  unfold aggregate35
  rw [mul_eq_zero,aggregate16_zero_iff,Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

noncomputable def rootChoice (p : Fin 8 × Bool) : ℂ :=
  if p.2 then rootPlus p.1 else rootMinus p.1

theorem rootChoice_valid (p : Fin 8 × Bool) : quadratic p.1 (rootChoice p)=0 := by
  apply (quadratic_zero_iff p.1 _).mpr
  rcases p with ⟨i,b⟩
  cases b <;> simp [rootChoice]

theorem rootChoice_injective : Function.Injective rootChoice := by
  intro p q h
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,c⟩
  have hij : i=j := by
    by_contra hn
    have hi := rootChoice_valid (i,b)
    have hj := rootChoice_valid (j,c)
    rw [←h] at hj
    exact quadratics_disjoint i j hn _ hi hj
  subst j
  cases b <;> cases c <;> simp [rootChoice] at h ⊢
  · exact False.elim (branches_distinct i h.symm)
  · exact False.elim (branches_distinct i h)

noncomputable def allValue : Sum (Fin 19) (Fin 8 × Bool) → ℂ
  | .inl j => (rationalValue j:ℂ)
  | .inr p => rootChoice p

theorem allValue_injective : Function.Injective allValue := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      change (rationalValue i:ℂ)=(rationalValue j:ℂ) at h
      have hh : rationalValue i=rationalValue j := by exact_mod_cast h
      exact congrArg Sum.inl (rationalValue_injective hh)
    | inr p =>
      have hz := rootChoice_valid p
      change (rationalValue i:ℂ)=rootChoice p at h
      rw [←h] at hz
      exact False.elim (rational_quadratic_nonzero p.1 i hz)
  | inr p =>
    cases b with
    | inl i =>
      have hz := rootChoice_valid p
      change rootChoice p=(rationalValue i:ℂ) at h
      rw [h] at hz
      exact False.elim (rational_quadratic_nonzero p.1 i hz)
    | inr q =>
      exact congrArg Sum.inr (rootChoice_injective h)

noncomputable def finiteCandidates : Finset ℂ :=
  Finset.univ.image allValue

theorem finiteCandidates_card : finiteCandidates.card=35 := by
  unfold finiteCandidates
  rw [Finset.card_image_of_injective _ allValue_injective]
  simp

noncomputable def candidatePolynomial : Polynomial ℂ :=
  ∏ i : Sum (Fin 19) (Fin 8 × Bool), (Polynomial.X-Polynomial.C (allValue i))

theorem candidatePolynomial_degree : candidatePolynomial.natDegree=35 := by
  unfold candidatePolynomial
  rw [Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp

#print axioms rootChoice_valid
#print axioms rootChoice_injective
#print axioms allValue_injective
#print axioms finiteCandidates_card
#print axioms candidatePolynomial_degree

/-- Universal residual test: exact nonnegative sum, no cancellation of
different complex components can mimic a simultaneous zero. -/
theorem residual_energy_zero_iff {I : Type*} [Fintype I] (r : I → ℂ) :
    (∑ i, Complex.normSq (r i))=0 ↔ ∀ i,r i=0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)]
  simp [Complex.normSq_eq_zero]

#print axioms radical_square
#print axioms discriminant_nonzero
#print axioms radical_nonzero
#print axioms quadratic_factor
#print axioms quadratic_zero_iff
#print axioms branches_distinct
#print axioms resultant_ne
#print axioms common_root_resultant
#print axioms quadratics_disjoint
#print axioms aggregate16_zero_iff
#print axioms rationalValue_injective
#print axioms rational_quadratic_nonzero
#print axioms aggregate35_zero_iff
#print axioms residual_energy_zero_iff
end AlgebraicCandidates
end ATK.ParametricCore

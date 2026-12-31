import ATK.LEGI.Evolution
import Mathlib.Tactic
namespace ATK.LEGI.GenesisAlgebra
open ATK.LEGI

def basis (i : Fin 4) : Quad ℝ :=
  if i = 0 then ⟨1,0,0,0⟩ else if i = 1 then ⟨0,1,0,0⟩ else
  if i = 2 then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩

theorem basis_implies_associative (p : ProductParams)
    (h : ∀ i j k : Fin 4, product p (product p (basis i) (basis j)) (basis k) =
      product p (basis i) (product p (basis j) (basis k))) (x y z : Quad ℝ) :
    product p (product p x y) z = product p x (product p y z) := by
  have h112 := congrArg Quad.c (h 1 1 2)
  norm_num [product, basis] at h112
  have h113 := congrArg Quad.d (h 1 1 3)
  norm_num [product, basis] at h113
  have h121 := congrArg Quad.c (h 1 2 1)
  norm_num [product, basis] at h121
  have h122 := congrArg Quad.b (h 1 2 2)
  norm_num [product, basis] at h122
  have h123 := congrArg Quad.a (h 1 2 3)
  norm_num [product, basis] at h123
  have h131 := congrArg Quad.d (h 1 3 1)
  norm_num [product, basis] at h131
  have h132 := congrArg Quad.a (h 1 3 2)
  norm_num [product, basis] at h132
  have h133 := congrArg Quad.b (h 1 3 3)
  norm_num [product, basis] at h133
  have h211 := congrArg Quad.c (h 2 1 1)
  norm_num [product, basis] at h211
  have h212 := congrArg Quad.b (h 2 1 2)
  norm_num [product, basis] at h212
  have h213 := congrArg Quad.a (h 2 1 3)
  norm_num [product, basis] at h213
  have h221 := congrArg Quad.b (h 2 2 1)
  norm_num [product, basis] at h221
  have h223 := congrArg Quad.d (h 2 2 3)
  norm_num [product, basis] at h223
  have h231 := congrArg Quad.a (h 2 3 1)
  norm_num [product, basis] at h231
  have h232 := congrArg Quad.d (h 2 3 2)
  norm_num [product, basis] at h232
  have h233 := congrArg Quad.c (h 2 3 3)
  norm_num [product, basis] at h233
  have h311 := congrArg Quad.d (h 3 1 1)
  norm_num [product, basis] at h311
  have h312 := congrArg Quad.a (h 3 1 2)
  norm_num [product, basis] at h312
  have h313 := congrArg Quad.b (h 3 1 3)
  norm_num [product, basis] at h313
  have h321 := congrArg Quad.a (h 3 2 1)
  norm_num [product, basis] at h321
  have h322 := congrArg Quad.d (h 3 2 2)
  norm_num [product, basis] at h322
  have h323 := congrArg Quad.c (h 3 2 3)
  norm_num [product, basis] at h323
  have h331 := congrArg Quad.b (h 3 3 1)
  norm_num [product, basis] at h331
  have h332 := congrArg Quad.c (h 3 3 2)
  norm_num [product, basis] at h332
  simp only [product, Quad.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (x.b*y.c*z.d)*h123 + (x.b*y.d*z.c)*h132 + (x.c*y.b*z.d)*h213 + (x.c*y.d*z.b)*h231 + (x.d*y.b*z.c)*h312 + (x.d*y.c*z.b)*h321
  · linear_combination (x.b*y.c*z.c)*h122 + (x.b*y.d*z.d)*h133 + (x.c*y.b*z.c)*h212 + (x.c*y.c*z.b)*h221 + (x.d*y.b*z.d)*h313 + (x.d*y.d*z.b)*h331
  · linear_combination (x.b*y.b*z.c)*h112 + (x.b*y.c*z.b)*h121 + (x.c*y.b*z.b)*h211 + (x.c*y.d*z.d)*h233 + (x.d*y.c*z.d)*h323 + (x.d*y.d*z.c)*h332
  · linear_combination (x.b*y.b*z.d)*h113 + (x.b*y.d*z.b)*h131 + (x.c*y.c*z.d)*h223 + (x.c*y.d*z.c)*h232 + (x.d*y.b*z.b)*h311 + (x.d*y.c*z.c)*h322
theorem basis_assoc_iff (p : ProductParams) :
    (∀ i j k : Fin 4, product p (product p (basis i) (basis j)) (basis k) =
      product p (basis i) (product p (basis j) (basis k))) ↔
    (∀ x y z : Quad ℝ, product p (product p x y) z = product p x (product p y z)) :=
  ⟨basis_implies_associative p, fun h _ _ _ => h _ _ _⟩

structure Conditions (p : ProductParams) : Prop where
  A1 : p.alpha = p.eta * p.kappa
  A2 : p.alpha = p.lam * p.theta
  B1 : p.beta = p.epsilon * p.kappa
  B2 : p.beta = p.delta * p.lam
  G1 : p.gamma = p.delta * p.eta
  G2 : p.gamma = p.epsilon * p.theta
  C1 : p.kappa * p.theta = p.eta * p.lam
  C2 : p.delta * p.kappa = p.epsilon * p.lam
  C3 : p.delta * p.theta = p.epsilon * p.eta

theorem conditions_of_basis (p : ProductParams)
    (h : ∀ i j k : Fin 4, product p (product p (basis i) (basis j)) (basis k) =
      product p (basis i) (product p (basis j) (basis k))) : Conditions p := by
  constructor
  · have hh := congrArg Quad.c (h 1 1 2)
    norm_num [product, basis] at hh
    linear_combination hh
  · have hh := congrArg Quad.c (h 2 1 1)
    norm_num [product, basis] at hh
    linear_combination -hh
  · have hh := congrArg Quad.b (h 1 2 2)
    norm_num [product, basis] at hh
    linear_combination -hh
  · have hh := congrArg Quad.b (h 2 2 1)
    norm_num [product, basis] at hh
    linear_combination hh
  · have hh := congrArg Quad.b (h 1 3 3)
    norm_num [product, basis] at hh
    linear_combination -hh
  · have hh := congrArg Quad.b (h 3 3 1)
    norm_num [product, basis] at hh
    linear_combination hh
  · have hh := congrArg Quad.c (h 1 2 1)
    norm_num [product, basis] at hh
    linear_combination hh
  · have hh := congrArg Quad.b (h 2 1 2)
    norm_num [product, basis] at hh
    linear_combination -hh
  · have hh := congrArg Quad.b (h 3 1 3)
    norm_num [product, basis] at hh
    linear_combination hh

theorem basis_of_conditions (p : ProductParams) (h : Conditions p)
    (i j k : Fin 4) :
    product p (product p (basis i) (basis j)) (basis k) =
      product p (basis i) (product p (basis j) (basis k)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [basis, product, Quad.mk.injEq]
  all_goals first
    | linear_combination h.A1
    | linear_combination -h.A1
    | linear_combination h.A2
    | linear_combination -h.A2
    | linear_combination h.B1
    | linear_combination -h.B1
    | linear_combination h.B2
    | linear_combination -h.B2
    | linear_combination h.G1
    | linear_combination -h.G1
    | linear_combination h.G2
    | linear_combination -h.G2
    | linear_combination h.C1
    | linear_combination -h.C1
    | linear_combination h.C2
    | linear_combination -h.C2
    | linear_combination h.C3
    | linear_combination -h.C3
    | linear_combination -p.delta*h.A1 + p.kappa*h.G1
    | linear_combination -p.epsilon*h.A1 + p.eta*h.B1
    | linear_combination -p.eta*h.B2 + p.lam*h.G1
    | linear_combination p.delta*h.A2 - p.theta*h.B2
    | linear_combination p.theta*h.B1 - p.kappa*h.G2
    | linear_combination p.epsilon*h.A2 - p.lam*h.G2

theorem associative_iff_conditions (p : ProductParams) :
    (∀ x y z : Quad ℝ, product p (product p x y) z = product p x (product p y z)) ↔
      Conditions p :=
  ⟨fun h => conditions_of_basis p (fun _ _ _ => h _ _ _),
   fun h => basis_implies_associative p (basis_of_conditions p h)⟩

def conditionResidual (p : ProductParams) : Fin 9 → ℝ :=
  ![p.alpha - p.eta*p.kappa, p.alpha-p.lam*p.theta,
    p.beta-p.epsilon*p.kappa, p.beta-p.delta*p.lam,
    p.gamma-p.delta*p.eta,p.gamma-p.epsilon*p.theta,
    p.kappa*p.theta-p.eta*p.lam,p.delta*p.kappa-p.epsilon*p.lam,
    p.delta*p.theta-p.epsilon*p.eta]

theorem nine_conditions_irredundant (i : Fin 9) :
    ∃ p : ProductParams, conditionResidual p i ≠ 0 ∧
      ∀ j : Fin 9, j ≠ i → conditionResidual p j = 0 := by
  fin_cases i
  · refine ⟨⟨-1,0,0,0,0,0,-1,0,1⟩, ?_, ?_⟩
    · norm_num [conditionResidual]
    · intro j hj
      fin_cases j <;> norm_num [conditionResidual] at *
  · refine ⟨⟨-1,0,0,0,0,-1,0,1,0⟩, ?_, ?_⟩
    · norm_num [conditionResidual]
    · intro j hj
      fin_cases j <;> norm_num [conditionResidual] at *
  · refine ⟨⟨0,-1,0,-1,0,0,0,0,1⟩, ?_, ?_⟩
    · norm_num [conditionResidual]
    · intro j hj
      fin_cases j <;> norm_num [conditionResidual] at *
  · refine ⟨⟨0,-1,0,0,-1,0,0,1,0⟩, ?_, ?_⟩
    · norm_num [conditionResidual]
    · intro j hj
      fin_cases j <;> norm_num [conditionResidual] at *
  · refine ⟨⟨0,0,-1,0,-1,0,1,0,0⟩, ?_, ?_⟩
    · norm_num [conditionResidual]
    · intro j hj
      fin_cases j <;> norm_num [conditionResidual] at *
  · refine ⟨⟨0,0,-1,-1,0,1,0,0,0⟩, ?_, ?_⟩
    · norm_num [conditionResidual]
    · intro j hj
      fin_cases j <;> norm_num [conditionResidual] at *
  · refine ⟨⟨0,0,0,0,0,-1,0,0,-1⟩, ?_, ?_⟩
    · norm_num [conditionResidual]
    · intro j hj
      fin_cases j <;> norm_num [conditionResidual] at *
  · refine ⟨⟨0,0,0,-1,0,0,0,-1,0⟩, ?_, ?_⟩
    · norm_num [conditionResidual]
    · intro j hj
      fin_cases j <;> norm_num [conditionResidual] at *
  · refine ⟨⟨0,0,0,-1,0,0,-1,0,0⟩, ?_, ?_⟩
    · norm_num [conditionResidual]
    · intro j hj
      fin_cases j <;> norm_num [conditionResidual] at *

theorem six_square_equations_insufficient :
    ∃ p : ProductParams,
      p.alpha = p.eta*p.kappa ∧ p.alpha = p.lam*p.theta ∧
      p.beta = p.epsilon*p.kappa ∧ p.beta = p.delta*p.lam ∧
      p.gamma = p.delta*p.eta ∧ p.gamma = p.epsilon*p.theta ∧
      ¬ (∀ x y z : Quad ℝ, product p (product p x y) z = product p x (product p y z)) := by
  refine ⟨⟨2,2,2,1,2,2,1,1,2⟩, ?_⟩
  norm_num
  refine ⟨basis 1, basis 2, basis 1, ?_⟩
  norm_num [basis, product, Quad.mk.injEq]

end ATK.LEGI.GenesisAlgebra
#print axioms ATK.LEGI.GenesisAlgebra.basis_implies_associative
#print axioms ATK.LEGI.GenesisAlgebra.basis_assoc_iff

#print axioms ATK.LEGI.GenesisAlgebra.conditions_of_basis
#print axioms ATK.LEGI.GenesisAlgebra.basis_of_conditions
#print axioms ATK.LEGI.GenesisAlgebra.associative_iff_conditions

#print axioms ATK.LEGI.GenesisAlgebra.nine_conditions_irredundant
#print axioms ATK.LEGI.GenesisAlgebra.six_square_equations_insufficient


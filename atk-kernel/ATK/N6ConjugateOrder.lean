import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Star

open Complex
open scoped ComplexConjugate
namespace ATK.N6ConjugateOrder

theorem deriv_conjugate_symmetry (f : ℂ → ℂ)
    (hf : ∀ z, f (conj z) = conj (f z)) :
    ∀ z, deriv f (conj z) = conj (deriv f z) := by
  have he : (conj : ℂ → ℂ) ∘ f ∘ (conj : ℂ → ℂ) = f := by
    funext z
    simp [Function.comp_def,hf]
  have hd := deriv_conj_conj (f := f)
  rw [he] at hd
  intro z
  have hz := congrFun hd (conj z)
  simpa [Function.comp_def] using hz

theorem iterated_conjugate_symmetry (f : ℂ → ℂ)
    (hf : ∀ z, f (conj z) = conj (f z)) (n : ℕ) :
    ∀ z, iteratedDeriv n f (conj z) = conj (iteratedDeriv n f z) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact deriv_conjugate_symmetry _ ih

theorem conjugate_order_nat (f : ℂ → ℂ) (z : ℂ)
    (hf : ∀ w, f (conj w) = conj (f w))
    (ha : AnalyticAt ℂ f z) (hac : AnalyticAt ℂ f (conj z))
    (hfin : analyticOrderAt f z ≠ ⊤) :
    analyticOrderNatAt f (conj z) = analyticOrderNatAt f z := by
  let n := analyticOrderNatAt f z
  have horder : analyticOrderAt f z = n := (Nat.cast_analyticOrderNatAt hfin).symm
  have hh := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp horder
  have hc : analyticOrderAt f (conj z) = n := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hac).mpr
    constructor
    · intro k hk
      rw [iterated_conjugate_symmetry f hf k z,hh.1 k hk,map_zero]
    · rw [iterated_conjugate_symmetry f hf n z]
      exact (map_ne_zero _).2 hh.2
  unfold analyticOrderNatAt
  rw [hc,horder]

end ATK.N6ConjugateOrder
#print axioms ATK.N6ConjugateOrder.deriv_conjugate_symmetry
#print axioms ATK.N6ConjugateOrder.iterated_conjugate_symmetry
#print axioms ATK.N6ConjugateOrder.conjugate_order_nat

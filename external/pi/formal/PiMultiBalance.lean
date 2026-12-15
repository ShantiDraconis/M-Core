import Mathlib
namespace PiMultiBalance
theorem relative_balance (a b p q : ℤ) (h : a - b = p - q) : p - a = q - b := by omega
theorem parity_balance (p q n : ℕ) (h : p + q = n) (e : p = q) : n = 2 * p := by omega
theorem energy_step (s e : ℤ) (h : e = 1 ∨ e = -1) : (s+e)^2 - s^2 = 2*s*e+1 := by rcases h with h|h <;> rw [h] <;> ring
theorem vector_return (a b : Fin 10 → ℤ) (m n : ℤ) (h : ∀ i, 10*a i-m=10*b i-n) : ∀ i, 10*(b i-a i)=n-m := by intro i; have hi := h i; omega
theorem witness36 : (18 : ℕ)+18=36 ∧ 18=18 := by decide
theorem relativeWitness : (998542 : ℤ)-71878=926664 ∧ 926664=2*463332 := by decide
theorem census : (105967+105771+106092+106334+106105+106432+105482+105921+106054+106194 : ℕ)=1060352 := by decide
#print axioms relative_balance
#print axioms parity_balance
#print axioms energy_step
#print axioms vector_return
#print axioms witness36
#print axioms relativeWitness
#print axioms census
end PiMultiBalance

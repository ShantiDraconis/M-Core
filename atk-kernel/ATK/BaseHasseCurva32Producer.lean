import ATK.BaseHasseCurva32
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset
namespace ATK.BaseHasseCurva32
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem traco_zero_of_card_mod_four (hF : ringChar F ≠ 2)
    (hmod : Fintype.card F % 4 = 3) :
    ∑ x : F, quadraticChar F (x ^ 3 - x) = 0 := by
  apply traco_zero hF
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  rw [FiniteField.isSquare_neg_one_iff]
  exact not_not_intro hmod

theorem trace_zero_for_prime_three_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) = 0 := by
  apply traco_zero_of_card_mod_four
  · rw [ZMod.ringChar_zmod_n]
    omega
  · rwa [ZMod.card]
theorem soma_diagonal_of_card_not_three (hF : ringChar F ≠ 2)
    (hmod : Fintype.card F % 4 ≠ 3) (x : F) :
    ∑ y : F, (if x ^ 2 = y ^ 2 then quadraticChar F (x*y) else 0) =
      if x = 0 then 0 else 2 := by
  apply soma_diagonal hF
  apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
  exact FiniteField.isSquare_neg_one_iff.mpr hmod

theorem hasse_pontos_odd_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((p : ℤ) + 1 - (1 + (univ.filter fun q : ZMod p × ZMod p =>
      q.2 ^ 2 = q.1 ^ 3 - q.1).card)) ^ 2 ≤ 4 * (p : ℤ) := by
  have hF : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  simpa only [ZMod.card] using hasse_pontos (F := ZMod p) hF

end ATK.BaseHasseCurva32


#print axioms ATK.BaseHasseCurva32.traco_zero
#print axioms ATK.BaseHasseCurva32.traco_zero_of_card_mod_four
#print axioms ATK.BaseHasseCurva32.trace_zero_for_prime_three_mod_four
#print axioms ATK.BaseHasseCurva32.soma_diagonal_of_card_not_three
#print axioms ATK.BaseHasseCurva32.hasse_pontos_odd_prime

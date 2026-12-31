import ATK.BealUnitEvenOutput20261231

namespace ATK.BealUnitEvenOutput
set_option maxHeartbeats 20000
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentPrecision

/-- Unit summands with even output require the other base to be even
and not a power of any single prime. This is independent of the
previously established modular filters. -/
def UnitEvenOutputRestriction (a b z : ℕ) : Prop :=
  ((a=1 ∧ 2∣z) → ¬Odd b ∧ ¬∃ p k : ℕ, p.Prime ∧ b=p^k) ∧
  ((b=1 ∧ 2∣z) → ¬Odd a ∧ ¬∃ p k : ℕ, p.Prime ∧ a=p^k)

theorem unit_even_output_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hx : 2≤x) (hy : 2≤y) (hz : 2<z)
    (h : a^x+b^y=c^z) : UnitEvenOutputRestriction a b z := by
  constructor
  · rintro ⟨ha1,hze⟩
    have he : 1+b^y=c^z := by simpa only [ha1,one_pow] using h
    refine ⟨fun hodd => unit_odd_even_output_excluded hb hodd hy hze he,?_⟩
    rintro ⟨p,k,hp,hbk⟩
    exact unit_prime_power_even_output_excluded hp hz hze (by simpa only [hbk] using he)
  · rintro ⟨hb1,hze⟩
    have he : 1+a^x=c^z := by simpa only [hb1,one_pow,add_comm] using h
    refine ⟨fun hodd => unit_odd_even_output_excluded ha hodd hx hze he,?_⟩
    rintro ⟨p,k,hp,hak⟩
    exact unit_prime_power_even_output_excluded hp hz hze (by simpa only [hak] using he)

#print axioms unit_even_output_restriction_of_solution
end ATK.BealUnitEvenOutput

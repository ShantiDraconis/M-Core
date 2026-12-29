import ATK.BealOddPrimePower56
namespace ATK.BealOddPrimePower56

theorem square_gap_exact {p N B C : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hB : 0 < B) (hpc : ¬ p ∣ B) (h : p^N + B^2 = C^2) :
    C = B+1 ∧ p^N = 2*B+1 := by
  have he := odd_prime_power_square_gap hp hp2 hB hpc h
  refine ⟨he,?_⟩
  rw [he] at h
  nlinarith

/-- Even exponents reduce to a consecutive pair of actual perfect powers and
an odd prime-power identity. This is an exact residual, not a proof of Catalan. -/
theorem even_power_residual {p l b c x y z : ℕ}
    (hp : Nat.Prime p) (hp2 : 2 < p) (hl : 0<l) (hb : 0<b)
    (hcop : Nat.Coprime (p^l) b)
    (h : (p^l)^x+b^(2*y)=c^(2*z)) :
    c^z=b^y+1 ∧ p^(l*x)=2*b^y+1 := by
  have hpb : ¬ p ∣ b := (hp.coprime_iff_not_dvd).mp
    (hcop.coprime_dvd_left (dvd_pow_self p hl.ne'))
  have hB : 0 < b^y := pow_pos hb _
  have hc : ¬ p ∣ b^y := fun h => hpb (hp.dvd_of_dvd_pow h)
  apply square_gap_exact hp hp2 hB hc
  simpa only [←pow_mul, mul_comm y 2, mul_comm z 2] using h

#print axioms square_gap_exact
#print axioms even_power_residual
end ATK.BealOddPrimePower56

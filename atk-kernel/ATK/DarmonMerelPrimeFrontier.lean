import ATK.DarmonMerelParcial20261230
import ATK.BealCompleto

namespace ATK.DarmonMerelPrimeFrontier
open ATK.BealDarmonMerel ATK.DarmonMerelParcial

theorem prime_ge_five_dvd {n : ℕ} (hn : 2 ≤ n)
    (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
  refine ⟨p, hp, ?_, hpd⟩
  have hp2 := hp.two_le
  by_contra h
  have hc : p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases hc with h | h | h
  · exact h2 (h ▸ hpd)
  · exact h3 (h ▸ hpd)
  · exact (by decide : ¬ Nat.Prime 4) (h ▸ hp)

theorem square_exponent_cover {n : ℕ} (hn : 4 ≤ n) :
    4 ∣ n ∨ 6 ∣ n ∨ 9 ∣ n ∨ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n := by
  by_cases hn2 : 2 ∣ n
  · obtain ⟨k,rfl⟩ := hn2
    by_cases hk2 : 2 ∣ k
    · obtain ⟨j,rfl⟩ := hk2
      exact Or.inl ⟨j,by omega⟩
    by_cases hk3 : 3 ∣ k
    · obtain ⟨j,rfl⟩ := hk3
      exact Or.inr (Or.inl ⟨j,by omega⟩)
    obtain ⟨p,hp,h5,hd⟩ := prime_ge_five_dvd (n:=k) (by omega) hk2 hk3
    exact Or.inr (Or.inr (Or.inr ⟨p,hp,h5,dvd_mul_of_dvd_right hd 2⟩))
  · by_cases hn3 : 3 ∣ n
    · obtain ⟨k,rfl⟩ := hn3
      have hk2 : ¬ 2 ∣ k := fun h => hn2 (dvd_mul_of_dvd_right h 3)
      by_cases hk3 : 3 ∣ k
      · obtain ⟨j,rfl⟩ := hk3
        exact Or.inr (Or.inr (Or.inl ⟨j,by omega⟩))
      obtain ⟨p,hp,h5,hd⟩ := prime_ge_five_dvd (n:=k) (by omega) hk2 hk3
      exact Or.inr (Or.inr (Or.inr ⟨p,hp,h5,dvd_mul_of_dvd_right hd 3⟩))
    · exact Or.inr (Or.inr (Or.inr (prime_ge_five_dvd (by omega) hn2 hn3)))

theorem cube_exponent_cover {n : ℕ} (hn : 3 ≤ n) :
    3 ∣ n ∨ 4 ∣ n ∨ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n := by
  by_cases hn3 : 3 ∣ n
  · exact Or.inl hn3
  have hn4 : 4 ≤ n := by
    by_contra h
    have : n = 3 := by omega
    subst n
    exact hn3 (dvd_refl 3)
  rcases square_exponent_cover hn4 with h4|h6|h9|hp
  · exact Or.inr (Or.inl h4)
  · exact False.elim (hn3 (dvd_trans (by decide : 3 ∣ 6) h6))
  · exact False.elim (hn3 (dvd_trans (by decide : 3 ∣ 9) h9))
  · exact Or.inr (Or.inr hp)

def Exclusion (n m : ℕ) : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → Nat.Coprime A B → A^n+B^n ≠ C^m

theorem exclusion_downward (n k m : ℕ) (h : Exclusion n m) :
    Exclusion (n*k) m := by
  intro A B C hA hB hab he
  apply h (A^k) (B^k) C (pow_pos hA _) (pow_pos hB _) (Nat.Coprime.pow _ _ hab)
  rw [← pow_mul,← pow_mul,mul_comm k n]
  exact he

theorem exclusion_of_dvd {n N m : ℕ} (hd : n ∣ N) (h : Exclusion n m) :
    Exclusion N m := by
  obtain ⟨k,rfl⟩ := hd
  exact exclusion_downward n k m h

/-- Exact reduced square obligation, retaining 6 and 9 plus primes ≥ 5. -/
def SquareFrontier : Prop :=
  Exclusion 6 2 ∧ Exclusion 9 2 ∧ ∀ p : ℕ, p.Prime → 5 ≤ p → Exclusion p 2

/-- Exact reduced cube obligation, retaining 4 plus primes ≥ 5. -/
def CubeFrontier : Prop :=
  Exclusion 4 3 ∧ ∀ p : ℕ, p.Prime → 5 ≤ p → Exclusion p 3

theorem square_iff_frontier : DarmonMerelSq ↔ SquareFrontier := by
  constructor
  · intro h
    exact ⟨fun A B C hA hB hab => h 6 A B C (by decide) hA hB hab,
      fun A B C hA hB hab => h 9 A B C (by decide) hA hB hab,
      fun p _ hp A B C hA hB hab => h p A B C (by omega) hA hB hab⟩
  · rintro ⟨h6,h9,hp⟩ n A B C hn hA hB hab
    rcases square_exponent_cover hn with h4 | hd6 | hd9 | ⟨p,hpp,hp5,hd⟩
    · exact dm_sq_mult4 n A B C h4 hA hB
    · exact exclusion_of_dvd hd6 h6 A B C hA hB hab
    · exact exclusion_of_dvd hd9 h9 A B C hA hB hab
    · exact exclusion_of_dvd hd (hp p hpp hp5) A B C hA hB hab

theorem cube_iff_frontier : DarmonMerelCube ↔ CubeFrontier := by
  constructor
  · intro h
    exact ⟨fun A B C hA hB hab => h 4 A B C (by decide) hA hB hab,
      fun p _ hp A B C hA hB hab => h p A B C (by omega) hA hB hab⟩
  · rintro ⟨h4,hp⟩ n A B C hn hA hB hab
    rcases cube_exponent_cover hn with h3 | hd4 | ⟨p,hpp,hp5,hd⟩
    · exact dm_cube_mult3 n A B C h3 hA hB
    · exact exclusion_of_dvd hd4 h4 A B C hA hB hab
    · exact exclusion_of_dvd hd (hp p hpp hp5) A B C hA hB hab

theorem darmon_merel_iff_prime_frontier :
    DarmonMerel ↔ SquareFrontier ∧ CubeFrontier :=
  and_congr square_iff_frontier cube_iff_frontier

/-- Original consumer, exactly the same residual and FLT hypothesis. -/
theorem beal_original_consumer_prime_frontier
    (hFLT : FermatLastTheorem) (h : SquareFrontier ∧ CubeFrontier) :
    ATK.Conditional.Beal.BealConjectureQ ↔ ATK.BealCompleto.ExclusaoResidualFinal :=
  ATK.BealCompleto.beal_teorema_completo hFLT (darmon_merel_iff_prime_frontier.mpr h)

/-- A single-exponent kernel cover for the original primitive Beal problem. -/
theorem primitive_exponent_cover {n : ℕ} (hn : 2 < n) :
    ∃ p : ℕ, (p = 4 ∨ p.Prime ∧ 3 ≤ p) ∧ p ∣ n := by
  rcases cube_exponent_cover (n:=n) (by omega) with h3|h4|⟨p,hp,h5,hd⟩
  · exact ⟨3, Or.inr ⟨by decide,by decide⟩,h3⟩
  · exact ⟨4, Or.inl rfl,h4⟩
  · exact ⟨p, Or.inr ⟨hp,by omega⟩,hd⟩

def BealPrimePrimitive : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c →
    (x=4 ∨ x.Prime ∧ 3≤x) → (y=4 ∨ y.Prime ∧ 3≤y) →
    (z=4 ∨ z.Prime ∧ 3≤z) → Nat.Coprime a b → a^x+b^y≠c^z

theorem beal_primitive_iff_prime :
    ATK.BealReduction.BealPrimitive ↔ BealPrimePrimitive := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz hab
    have hx' : 2<x := by rcases hx with h|h <;> omega
    have hy' : 2<y := by rcases hy with h|h <;> omega
    have hz' : 2<z := by rcases hz with h|h <;> omega
    exact h a b c x y z ha hb hc hx' hy' hz' hab
  · intro h a b c x y z ha hb hc hx hy hz hab he
    obtain ⟨p,hp,⟨u,rfl⟩⟩ := primitive_exponent_cover hx
    obtain ⟨q,hq,⟨v,rfl⟩⟩ := primitive_exponent_cover hy
    obtain ⟨r,hr,⟨w,rfl⟩⟩ := primitive_exponent_cover hz
    apply h (a^u) (b^v) (c^w) p q r (pow_pos ha _) (pow_pos hb _) (pow_pos hc _) hp hq hr
      (Nat.Coprime.pow _ _ hab)
    rw [← pow_mul,← pow_mul,← pow_mul,mul_comm u p,mul_comm v q,mul_comm w r]
    exact he

theorem beal_iff_prime_primitive :
    ATK.Conditional.Beal.BealConjectureQ ↔ BealPrimePrimitive :=
  ATK.BealReduction.beal_iff_primitive.trans beal_primitive_iff_prime

#print axioms prime_ge_five_dvd
#print axioms square_exponent_cover
#print axioms cube_exponent_cover
#print axioms exclusion_downward
#print axioms exclusion_of_dvd
#print axioms square_iff_frontier
#print axioms cube_iff_frontier
#print axioms darmon_merel_iff_prime_frontier
#print axioms beal_original_consumer_prime_frontier
#print axioms primitive_exponent_cover
#print axioms beal_primitive_iff_prime
#print axioms beal_iff_prime_primitive
end ATK.DarmonMerelPrimeFrontier

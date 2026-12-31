import ATK.BealProdutores931_20261231
import ATK.BealPrimePowerResidual20261231

-- Serve a: beal (cruzamento Q4 × Q6 do #313, linhas #1481/#1483). Restrição, não fechamento. Sem baixa.

/-! # Beal: Q4 e Q6 se cruzam pelo canal do primo repetido

O par #1481 (Q4) × #1483 (Q6) do #313 ficou como "só material" (#522): nenhuma família implica a outra. O que as
duas compartilham é o mesmo passo: em ambas um primo ímpar `p` aparece repetido em dois expoentes, e o canal
de ordem `all_prime_power_restriction_of_solution` (já no main, `ATK.BealPrimePowerChannel`, válido para toda
potência de primo ímpar) força, em toda solução coprima, um primo `l` na base oposta com `p ∣ l − 1`, `l ≠ p`.

* `canal_repetido`: dois expoentes iguais a um primo ímpar ⇒ canal na base oposta.
* `canal_F4_F6`: toda solução coprima em F4 ∪ F6 tem um canal de primo repetido.
* `sem_F4_F6_sem_canal`: exclusão de subclasse — se nenhuma das três bases tem primo `l ≡ 1 (mod p)` com `l ≠ p`
  para o primo repetido `p`, não há solução em F4 ∪ F6.

Sobre a restrição "para potência de qualquer primo" anunciada pela outra frente: para primo ímpar ela já está
no main (`AllPrimePowerRestriction`); o caso `p = 2` é o que os três módulos ausentes acrescentariam.
-/

namespace ATK.BealQ4Q6Canal
open ATK.BealProdutores931 ATK.BealResidualPrimeRepair ATK.BealPrimePowerChannel

/-- Canal de primo ímpar `p` em alguma das três bases. -/
def AlgumCanal (a b c p : ℕ) : Prop :=
  PrimePowerChannel a p 0 ∨ PrimePowerChannel b p 0 ∨ PrimePowerChannel c p 0

theorem primo_impar_de_allowed {e : ℕ} (he : allowed e) (h4 : e ≠ 4) : e.Prime ∧ Odd e := by
  rcases he with rfl | ⟨hp, h2⟩
  · exact absurd rfl h4
  · exact ⟨hp, hp.odd_of_ne_two (by omega)⟩

theorem canal_repetido {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : allowed x) (hy : allowed y) (hz : allowed z) (hab : a.Coprime b) (he : a ^ x + b ^ y = c ^ z)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hrep : (y = p ∧ z = p) ∨ (x = p ∧ z = p) ∨ (x = p ∧ y = p)) : AlgumCanal a b c p := by
  have R := all_prime_power_restriction_of_solution ha hb hc (by have := allowed_gt_two hx; omega)
    (by have := allowed_gt_two hy; omega) (allowed_gt_two hz) hab he p 0 hp hodd
  simp only [zero_add, pow_one] at R
  rcases hrep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (R.1 ⟨dvd_rfl, dvd_rfl⟩)
  · exact Or.inr (Or.inl (R.2.1 ⟨dvd_rfl, dvd_rfl⟩))
  · exact Or.inr (Or.inr (R.2.2 ⟨dvd_rfl, dvd_rfl⟩))

/-- **Cruzamento Q4 × Q6**: toda solução coprima em F4 ∪ F6 tem canal de primo repetido. -/
theorem canal_F4_F6 {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : allowed x) (hy : allowed y) (hz : allowed z) (hab : a.Coprime b) (he : a ^ x + b ^ y = c ^ z)
    (hF : F4 x y z ∨ F6 x y z) : ∃ p, p.Prime ∧ Odd p ∧ AlgumCanal a b c p := by
  have go := fun {p : ℕ} (hpo : p.Prime ∧ Odd p) hrep =>
    (⟨p, hpo.1, hpo.2, canal_repetido ha hb hc hx hy hz hab he hpo.1 hpo.2 hrep⟩ :
      ∃ p, p.Prime ∧ Odd p ∧ AlgumCanal a b c p)
  rcases hF with h | ⟨h4x, h4y, h4z, h⟩
  · rcases h with ⟨-, hy4, -, hyz⟩ | ⟨hx4, -, -, hxz⟩ | ⟨hx4, -, -, hxy⟩
    · exact go (primo_impar_de_allowed hy hy4) (Or.inl ⟨rfl, hyz.symm⟩)
    · exact go (primo_impar_de_allowed hx hx4) (Or.inr (Or.inl ⟨rfl, hxz.symm⟩))
    · exact go (primo_impar_de_allowed hx hx4) (Or.inr (Or.inr ⟨rfl, hxy.symm⟩))
  · rcases h with ⟨hxy, -⟩ | ⟨hxz, -⟩ | ⟨hyz, -⟩
    · exact go (primo_impar_de_allowed hx h4x) (Or.inr (Or.inr ⟨rfl, hxy.symm⟩))
    · exact go (primo_impar_de_allowed hx h4x) (Or.inr (Or.inl ⟨rfl, hxz.symm⟩))
    · exact go (primo_impar_de_allowed hy h4y) (Or.inl ⟨rfl, hyz.symm⟩)

/-- Exclusão de subclasse em F4 ∪ F6: sem canal possível, sem solução coprima. -/
theorem sem_F4_F6_sem_canal {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : allowed x) (hy : allowed y) (hz : allowed z) (hab : a.Coprime b)
    (hF : F4 x y z ∨ F6 x y z) (hsem : ∀ p, p.Prime → Odd p → ¬ AlgumCanal a b c p) :
    a ^ x + b ^ y ≠ c ^ z := fun he =>
  let ⟨p, hp, hodd, hcan⟩ := canal_F4_F6 ha hb hc hx hy hz hab he hF
  hsem p hp hodd hcan

#print axioms canal_repetido
#print axioms canal_F4_F6
#print axioms sem_F4_F6_sem_canal
end ATK.BealQ4Q6Canal

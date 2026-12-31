import ATK.BealQ4Q6Canal20261231

-- Serve a: beal (bloqueio do #523: excluir o canal em F4 ∪ F6). Exclusão de subclasse, não fecha família.

/-! # Beal F4 ∪ F6: o canal não cabe em base feita só de 2, 3 e p

Do #523 (`canal_repetido`): em toda solução coprima com primo ímpar `p` repetido em dois expoentes, a base oposta
tem um primo `l` com `p ∣ l − 1` e `l ≠ p`. Nenhum `l ∈ {2, 3}` serve (`p ∣ 1` e `p ∣ 2` são falsos para `p`
ímpar), e `l = p` está excluído. Logo:

* `canal_impossivel_23p`: base cujos fatores primos estão em `{2, 3, p}` não tem canal;
* `sem_solucao_repetido_base_23p`: com `p` repetido nos expoentes de `b` e `c` (resp. `a` e `c`, `a` e `b`),
  a base `a` (resp. `b`, `c`) não pode ser `{2, 3, p}`-lisa;
* `sem_F6_pp_q_c_23p`: em particular, `aᵖ + bᵖ = c^q` (assinatura F6 `(p,p,q)`) sem solução coprima se `c` é
  `{2, 3, p}`-lisa.

É uma exclusão de subclasse (um conjunto infinito de bases). O bloqueio do #523 continua: excluir o canal em
toda solução.
-/

namespace ATK.BealCanalBase23p
open ATK.BealProdutores931 ATK.BealResidualPrimeRepair ATK.BealPrimePowerChannel ATK.BealQ4Q6Canal

/-- Todos os fatores primos de `n` estão em `{2, 3, p}`. -/
def Liso23p (p n : ℕ) : Prop := ∀ l : ℕ, l.Prime → l ∣ n → l = 2 ∨ l = 3 ∨ l = p

theorem canal_impossivel_23p {p n : ℕ} (hp : p.Prime) (hodd : Odd p) (h : Liso23p p n) :
    ¬ PrimePowerChannel n p 0 := by
  rintro ⟨l, hl, hln, hdvd, hne⟩
  simp only [zero_add, pow_one] at hdvd
  have hp3 : 3 ≤ p := by
    have h2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
    have := hp.two_le; omega
  rcases h l hl hln with rfl | rfl | rfl
  · have h1 : p ∣ 1 := by simpa using hdvd
    have := Nat.le_of_dvd one_pos h1; omega
  · have := Nat.le_of_dvd (by norm_num) hdvd; omega
  · exact hne rfl

theorem sem_solucao_repetido_base_23p {a b c x y z p : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : allowed x) (hy : allowed y) (hz : allowed z) (hab : a.Coprime b)
    (hp : p.Prime) (hodd : Odd p)
    (hrep : (y = p ∧ z = p ∧ Liso23p p a) ∨ (x = p ∧ z = p ∧ Liso23p p b) ∨
      (x = p ∧ y = p ∧ Liso23p p c)) :
    a ^ x + b ^ y ≠ c ^ z := by
  intro he
  rcases hrep with ⟨h1, h2, hl⟩ | ⟨h1, h2, hl⟩ | ⟨h1, h2, hl⟩
  · have R := all_prime_power_restriction_of_solution ha hb hc (by have := allowed_gt_two hx; omega)
      (by have := allowed_gt_two hy; omega) (allowed_gt_two hz) hab he p 0 hp hodd
    simp only [zero_add, pow_one] at R
    exact canal_impossivel_23p hp hodd hl (by simpa using R.1 ⟨h1 ▸ dvd_rfl, h2 ▸ dvd_rfl⟩)
  · have R := all_prime_power_restriction_of_solution ha hb hc (by have := allowed_gt_two hx; omega)
      (by have := allowed_gt_two hy; omega) (allowed_gt_two hz) hab he p 0 hp hodd
    simp only [zero_add, pow_one] at R
    exact canal_impossivel_23p hp hodd hl (by simpa using R.2.1 ⟨h1 ▸ dvd_rfl, h2 ▸ dvd_rfl⟩)
  · have R := all_prime_power_restriction_of_solution ha hb hc (by have := allowed_gt_two hx; omega)
      (by have := allowed_gt_two hy; omega) (allowed_gt_two hz) hab he p 0 hp hodd
    simp only [zero_add, pow_one] at R
    exact canal_impossivel_23p hp hodd hl (by simpa using R.2.2 ⟨h1 ▸ dvd_rfl, h2 ▸ dvd_rfl⟩)

/-- F6 `(p,p,q)`: `aᵖ + bᵖ = c^q` sem solução coprima com `c` `{2,3,p}`-lisa. -/
theorem sem_F6_pp_q_c_23p {a b c p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : p.Prime) (hp2 : 2 < p) (hq : allowed q) (hab : a.Coprime b) (hl : Liso23p p c) :
    a ^ p + b ^ p ≠ c ^ q :=
  sem_solucao_repetido_base_23p ha hb hc (Or.inr ⟨hp, hp2⟩) (Or.inr ⟨hp, hp2⟩) hq hab hp
    (hp.odd_of_ne_two (by omega)) (Or.inr (Or.inr ⟨rfl, rfl, hl⟩))

#print axioms canal_impossivel_23p
#print axioms sem_solucao_repetido_base_23p
#print axioms sem_F6_pp_q_c_23p
end ATK.BealCanalBase23p

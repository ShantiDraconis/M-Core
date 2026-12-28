import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four
import ATK.Conditional.Beal

/-!
# Elo Beal.1: leis uniformes (todas as bases) para famílias infinitas de expoentes

Beal.1 pede a lei uniforme sobre todas as caixas. Aqui está a parte que o kernel fecha hoje, para
**todas as bases** de uma vez (não caixas finitas):

* `sem_solucao_de_flt`: se FLT vale para o expoente `n` e `n` divide `x`, `y` e `z`, então
  `aˣ + bʸ = cᶻ` não tem solução com `a, b, c > 0`.
* Com `fermatLastTheoremThree` e `fermatLastTheoremFour` da Mathlib (provas completas, sem axioma
  novo): Beal vale, sem solução nenhuma, sempre que `3` ou `4` divide os três expoentes
  (`beal_mult3`, `beal_mult4`, `beal_familia`).

O que falta da lei uniforme: os ternos de expoentes `> 2` cujo mdc não é múltiplo de `3` nem de
`4` (por exemplo `(3,3,4)`, `(3,4,5)`, `(5,5,5)`), onde Beal não se reduz a FLT já formalizado.
Elo continua PROOF_REQUIRED.
-/

namespace ATK.BealUniforme

theorem sem_solucao_de_flt {n : ℕ} (hn : FermatLastTheoremFor n) {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : n ∣ x) (hy : n ∣ y) (hz : n ∣ z) :
    a ^ x + b ^ y ≠ c ^ z := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hz
  rw [pow_mul', pow_mul', pow_mul']
  exact hn _ _ _ (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne') (pow_ne_zero _ hc.ne')

/-- Beal (forma com primo comum) para expoentes múltiplos de `n`, se FLT vale em `n`. -/
theorem beal_de_flt {n : ℕ} (hn : FermatLastTheoremFor n) {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : n ∣ x) (hy : n ∣ y) (hz : n ∣ z)
    (he : a ^ x + b ^ y = c ^ z) : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c :=
  absurd he (sem_solucao_de_flt hn ha hb hc hx hy hz)

theorem beal_mult3 {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 3 ∣ x) (hy : 3 ∣ y) (hz : 3 ∣ z) (he : a ^ x + b ^ y = c ^ z) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c :=
  beal_de_flt fermatLastTheoremThree ha hb hc hx hy hz he

theorem beal_mult4 {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 4 ∣ x) (hy : 4 ∣ y) (hz : 4 ∣ z) (he : a ^ x + b ^ y = c ^ z) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c :=
  beal_de_flt fermatLastTheoremFour ha hb hc hx hy hz he

/-- A família uniforme fechada: `3 ∣ gcd(x,y,z)` ou `4 ∣ gcd(x,y,z)`, todas as bases. -/
theorem beal_familia {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 3 ∣ Nat.gcd (Nat.gcd x y) z ∨ 4 ∣ Nat.gcd (Nat.gcd x y) z)
    (he : a ^ x + b ^ y = c ^ z) : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  have hgx : Nat.gcd (Nat.gcd x y) z ∣ x := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgy : Nat.gcd (Nat.gcd x y) z ∣ y := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hgz : Nat.gcd (Nat.gcd x y) z ∣ z := Nat.gcd_dvd_right _ _
  rcases hd with h | h
  · exact beal_mult3 ha hb hc (h.trans hgx) (h.trans hgy) (h.trans hgz) he
  · exact beal_mult4 ha hb hc (h.trans hgx) (h.trans hgy) (h.trans hgz) he

end ATK.BealUniforme

#print axioms ATK.BealUniforme.sem_solucao_de_flt
#print axioms ATK.BealUniforme.beal_mult3
#print axioms ATK.BealUniforme.beal_mult4
#print axioms ATK.BealUniforme.beal_familia


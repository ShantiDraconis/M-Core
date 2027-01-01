import ATK.BealQ3PonteDarmon20261231

-- Serve a: beal (Q3). Redução de Q3 inteira a pontes da literatura, todas como HIPÓTESES. Sem baixa.

/-! # Beal Q3 inteira sob quatro pontes

F3 = dois expoentes iguais a 4 e o terceiro diferente (primo ≥ 3). Orientações:

* `(4,4,q)`: q = 3 por Darmon–Merel (`DarmonMerelCube`, já no kernel como hipótese, `q3_443_de_dm`); q ≥ 5 por
  Bennett–Ellenberg–Ng (`PonteBEN`, #529).
* `(4,q,4)` e `(q,4,4)`: q ≥ 5 por `PonteQ44` e q = 3 por `Ponte344`.

`PonteQ44` é o caso α = 0 do Teorema 2.9 do survey "Generalised Fermat equation: a survey of solved cases"
(arXiv 2412.11933), que o atribui às referências [54, 55] (uma delas de A. Dąbrowski); a fonte primária do caso
α = 0 não foi conferida: **NÃO_VERIFICADO**. `Ponte344` é a assinatura (3,4,4), que a versão v2 do mesmo survey
atribui a Cohen, Number Theory II, Prop. 14.6.6; não conferida: **NÃO_VERIFICADO**.

* `q3_de_pontes`: `DarmonMerelCube → PonteBEN → PonteQ44 → Ponte344 → Q F3`.

Isto substitui, para Q3, a ponte parcial de Darmon (#530), que só cobre q ≥ 11 com q ≡ 1 mod 4 ou base par.
-/

namespace ATK.BealQ3Completa
open ATK.BealProdutores931 ATK.BealResidualPrimeRepair ATK.BealDarmonMerel ATK.BealQ3PonteBEN

/-- Teorema 2.9 (α = 0) do survey arXiv 2412.11933: `xᵖ + y⁴ = z⁴` sem solução primitiva, `p ≥ 5`. NÃO_VERIFICADO. -/
def PonteQ44 : Prop :=
  ∀ x y z p : ℕ, p.Prime → 5 ≤ p → 0 < x → 0 < y → 0 < z → y.Coprime z → x ^ p + y ^ 4 ≠ z ^ 4

/-- Assinatura (3,4,4): `x³ + y⁴ = z⁴` sem solução primitiva (Cohen, segundo o survey). NÃO_VERIFICADO. -/
def Ponte344 : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → y.Coprime z → x ^ 3 + y ^ 4 ≠ z ^ 4

theorem sem_q44 (h5 : PonteQ44) (h3 : Ponte344) {q : ℕ} (hq : allowed q) (hq4 : q ≠ 4) : Sem q 4 4 := by
  intro a b c ha hb hc _ _ hbc
  rcases hq with rfl | ⟨hp, h2⟩
  · exact absurd rfl hq4
  · by_cases h3q : q = 3
    · subst h3q; exact h3 a b c ha hb hc hbc
    · exact h5 a b c q hp (by omega) ha hb hc hbc

theorem q3_de_pontes (hDM : DarmonMerelCube) (hB : PonteBEN) (h5 : PonteQ44) (h3 : Ponte344) : Q F3 := by
  rintro x y z hx hy hz hF
  rcases hF with ⟨rfl, rfl, hz4⟩ | ⟨rfl, hy4, rfl⟩ | ⟨hx4, rfl, rfl⟩
  · -- (4,4,q)
    rcases hz with rfl | ⟨hp, h2⟩
    · exact absurd rfl hz4
    · by_cases h3z : z = 3
      · subst h3z; exact q3_443_de_dm hDM
      · intro a b c ha hb hc hab _ _
        exact q3_44q_de_ben hB ha hb hc (by omega) hab
  · -- (4,q,4): troca a e b
    intro a b c ha hb hc hab hac hbc
    rw [add_comm]
    exact sem_q44 h5 h3 hy hy4 b a c hb ha hc hab.symm hbc hac
  · exact sem_q44 h5 h3 hx hx4

#print axioms q3_de_pontes
end ATK.BealQ3Completa

import ATK.BealCanalDoisExiste20261231
import ATK.BealProdutores931_20261231

-- Serve a: beal (Q3). Consumidor do canal p = 2 na família F3 (dois expoentes iguais a 4).

/-! # Beal Q3 pelo canal p = 2

* `q3_soma_44q`: `a⁴ + b⁴ = c^q` (q ≥ 2) com `a, b` coprimos ⇒ todo primo ímpar de `c` é `≡ 1 mod 8` e `c` tem um.
* `q3_soma_44q_sub`: subclasse excluída — se `c` tem um primo ímpar `≢ 1 mod 8`, não há solução coprima.
* `q3_dif_4q4`: `a⁴ + b^q = c⁴` ⇒ `a` tem primo `≡ 1 mod 4`.

Restrições na família F3; Q3 continua aberta fora delas.
-/

namespace ATK.BealQ3CanalDois
open ATK.BealCanalDois

theorem q3_soma_44q {a b c q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hq : 2 ≤ q)
    (he : a ^ 4 + b ^ 4 = c ^ q) :
    (∀ l, l.Prime → l ∣ c → l ≠ 2 → 8 ∣ l - 1) ∧ ∃ l, l.Prime ∧ l ∣ c ∧ 8 ∣ l - 1 :=
  ⟨canal_dois_soma (k := 1) hab (by norm_num) (by norm_num) he (by omega),
   canal_dois_soma_existe (k := 1) ha hb hab (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq he⟩

theorem q3_soma_44q_sub {a b c q l : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hq : 2 ≤ q)
    (hl : l.Prime) (hlc : l ∣ c) (hl2 : l ≠ 2) (hl8 : ¬ 8 ∣ l - 1) : a ^ 4 + b ^ 4 ≠ c ^ q :=
  fun he => hl8 ((q3_soma_44q ha hb hab hq he).1 l hl hlc hl2)

theorem q3_dif_4q4 {a b c q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (he : a ^ q + b ^ 4 = c ^ 4) : ∃ l, l.Prime ∧ l ∣ a ∧ 4 ∣ l - 1 :=
  canal_dois_diferenca (k := 1) ha hb le_rfl hab (by norm_num) (by norm_num) he

#print axioms q3_soma_44q
#print axioms q3_soma_44q_sub
#print axioms q3_dif_4q4
end ATK.BealQ3CanalDois

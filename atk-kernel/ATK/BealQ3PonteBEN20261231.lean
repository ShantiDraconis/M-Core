import ATK.BealQ3CanalDois20261231

-- Serve a: beal (Q3). Ponte publicada como HIPÓTESE (CONDICIONAL), não baixa.

/-! # Beal Q3, orientação (4,4,q), sob a ponte de Bennett–Ellenberg–Ng

Fonte: M. A. Bennett, J. S. Ellenberg, N. C. Ng, "The Diophantine equation A⁴ + 2^δ B² = Cⁿ", Teorema 1:
sem solução em inteiros coprimos de `A⁴ + B² = Cⁿ` com `n ≥ 4` (texto conferido no PDF da página do autor;
periódico não conferido). Entra como hipótese `PonteBEN` (forma restrita a naturais positivos).

* `q3_44q_de_ben`: `PonteBEN → a⁴ + b⁴ ≠ c^q` para `q ≥ 4`, `a, b` coprimos positivos.

Orientações (4,q,4) e (q,4,4) e o expoente 3 não são cobertos por esta ponte.
-/

namespace ATK.BealQ3PonteBEN

/-- Bennett–Ellenberg–Ng, Teorema 1 (parte δ = 0), restrito a naturais positivos. HIPÓTESE. -/
def PonteBEN : Prop :=
  ∀ A B C n : ℕ, 0 < A → 0 < B → 0 < C → 4 ≤ n → A.Coprime B → A ^ 4 + B ^ 2 ≠ C ^ n

theorem q3_44q_de_ben (h : PonteBEN) {a b c q : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hq : 4 ≤ q)
    (hab : a.Coprime b) : a ^ 4 + b ^ 4 ≠ c ^ q := by
  have := h a (b ^ 2) c q ha (pow_pos hb 2) hc hq (hab.pow_right 2)
  rwa [← pow_mul] at this

#print axioms q3_44q_de_ben
end ATK.BealQ3PonteBEN

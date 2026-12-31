import ATK.BealQ3PonteBEN20261231

-- Serve a: beal (Q3). Ponte publicada como HIPÓTESE (CONDICIONAL), não baixa.

/-! # Beal Q3, orientações (4,q,4) e (q,4,4), sob a ponte de Darmon

Fonte: H. Darmon, "The equation x⁴ − y⁴ = z^p", Teorema I (sob Shimura–Taniyama, hoje teorema): para `p ≥ 11`
primo e `gcd(x, y) = 1`, sem solução não trivial se `p ≡ 1 mod 4`, e sem solução não trivial com `z` par.
Texto conferido no PDF da página do autor (McGill). Entra como hipótese `PonteDarmon44p`.

* `q3_4q4_de_darmon`: `a⁴ + b^q = c⁴` sem solução coprima para `q ≥ 11` primo com `q ≡ 1 mod 4` ou `b` par.
* `q3_q44_de_darmon`: a orientação simétrica.

Fica fora: `q ≡ 3 mod 4` com base ímpar, e `q ∈ {3, 5, 7}`.
-/

namespace ATK.BealQ3PonteDarmon

/-- Darmon, Teorema I, em naturais positivos (`x⁴ = y⁴ + zᵖ`). HIPÓTESE. -/
def PonteDarmon44p : Prop :=
  ∀ x y z p : ℕ, p.Prime → 11 ≤ p → 0 < x → 0 < y → 0 < z → x.Coprime y → x ^ 4 = y ^ 4 + z ^ p →
    p % 4 ≠ 1 ∧ ¬ 2 ∣ z

theorem q3_4q4_de_darmon (h : PonteDarmon44p) {a b c q : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hq : q.Prime) (hq11 : 11 ≤ q) (hab : a.Coprime b) (hcase : q % 4 = 1 ∨ 2 ∣ b) :
    a ^ 4 + b ^ q ≠ c ^ 4 := by
  intro he
  have hca : c.Coprime a := by
    rw [Nat.coprime_comm]; show Nat.gcd a c = 1
    by_contra hne
    obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hne
    have hla : l ∣ a := hld.trans (Nat.gcd_dvd_left a c)
    have hlc : l ∣ c := hld.trans (Nat.gcd_dvd_right a c)
    have h4 : l ∣ c ^ 4 := dvd_pow hlc (by norm_num)
    have h4a : l ∣ a ^ 4 := dvd_pow hla (by norm_num)
    have hbq : l ∣ b ^ q := (Nat.dvd_add_right h4a).1 (he ▸ h4)
    have hlb : l ∣ b := hl.dvd_of_dvd_pow hbq
    have := Nat.dvd_gcd hla hlb
    rw [hab.gcd_eq_one] at this; exact hl.one_lt.ne' (Nat.dvd_one.mp this)
  obtain ⟨h1, h2⟩ := h c a b q hq hq11 hc ha hb hca (by rw [← he])
  rcases hcase with h | h
  · exact h1 h
  · exact h2 h

theorem q3_q44_de_darmon (h : PonteDarmon44p) {a b c q : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hq : q.Prime) (hq11 : 11 ≤ q) (hab : a.Coprime b) (hcase : q % 4 = 1 ∨ 2 ∣ a) :
    a ^ q + b ^ 4 ≠ c ^ 4 := by
  rw [add_comm]; exact q3_4q4_de_darmon h hb ha hc hq hq11 hab.symm hcase

#print axioms q3_4q4_de_darmon
#print axioms q3_q44_de_darmon
end ATK.BealQ3PonteDarmon

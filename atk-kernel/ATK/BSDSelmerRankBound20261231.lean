import ATK.BSDEllipticSelmerCardinalityFormula20261230
import ATK.BSDEllipticSelmerUnconditional20261230
import ATK.Oraculo.Folhas20261229

-- Serve a: bsdB6 (lado algébrico do posto baixo). Não é baixa: dá cota superior do posto
-- pelo grupo de Selmer e mostra que Selmer só determina o posto quando Ш[n] é trivial.

/-! # Cota de Selmer para o posto de Mordell–Weil (ciclo Kummer → Selmer)

Entradas já provadas no kernel (PR #504, convertido no #509):
* `finite_elliptic_selmer`: `Sel_n(E/ℚ)` finito, sem hipótese;
* `selmer_cardinality_product`: `#Sel_n = #(E(ℚ)/nE(ℚ)) · #Ш[n]` (injeção de Kummer + sobrejeção em Ш[n]);
* `mw_quotient_cardinality`: `#(E(ℚ)/nE(ℚ)) = n^r · #E(ℚ)[n]` (Mordell–Weil).

Aqui:
* prova: `n^r · #E(ℚ)[n] ∣ #Sel_n`, logo `n^r ≤ #Sel_n`; critério computável de posto ≤ 1 e de posto 0;
* refutação do atalho: `#Sel_n = n^r · #E(ℚ)[n] ↔ #Ш[n] = 1`. A finitude de Selmer nunca dá a
  igualdade de posto sozinha; o defeito é exatamente `#Ш[n]`.
* ponte com B6 (Gross–Zagier–Kolyvagin): B6 para uma curva segue de (Selmer pequeno relativo ao
  posto analítico) ∧ (cota inferior `an ≤ r`). A primeira hipótese é falsa em geral (Ш[2] ≠ 0 com
  posto analítico 0), então esta rota não dá B6 universal. -/

open Classical WeierstrassCurve
namespace ATK.BSDSelmerRankBound
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient ATK.BSDEllipticUniversalKummer
open ATK.BSDEllipticSelmerCardinality ATK.BSDMordellWeilQuotientCardinality ATK.FiniteTorsionLayers
open ATK.LigacaoBSD ATK.BSDEllipticKummerExact ATK.BSDEllipticSelmerCardinalityFormula
open ATK.BSDEllipticSelmerUnconditional

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- `r(E)`: posto de Mordell–Weil como natural. -/
noncomputable abbrev r : ℕ := (postoMW E).toNat

/-- `#E(ℚ)[n]`. -/
noncomputable abbrev t (n : ℕ) : ℕ := Nat.card (layer E.toAffine.Point n)

/-- `#Ш(E)[n]`. -/
noncomputable abbrev s (n : ℕ) : ℕ := Nat.card (layer (sha E) n)

/-- `#Sel_n(E/ℚ)`. -/
noncomputable abbrev sel (n : ℕ) : ℕ := Nat.card (EllipticSelmer E n)

theorem t_pos {n : ℕ} (hn : 0 < n) : 0 < t E n := by
  letI : Finite (layer E.toAffine.Point n) := rational_torsion_layer_finite E hn
  exact Nat.card_pos

theorem s_pos {n : ℕ} (hn : 0 < n) : 0 < s E n := by
  letI := finite_sha_layer E n hn
  exact Nat.card_pos

/-- Fatoração exata e incondicional: `#Sel_n = (n^r · #E(ℚ)[n]) · #Ш[n]`. -/
theorem selmer_card_eq {n : ℕ} (hn : 0 < n) :
    sel E n = (n ^ r E * t E n) * s E n := by
  letI := finite_elliptic_selmer E n hn
  have h := selmer_cardinality_product E n hn
  change Nat.card (EllipticSelmer E n) =
      Nat.card (E.toAffine.Point ⧸ (nsmulAddMonoidHom (α:=E.toAffine.Point) n).range) *
      Nat.card (layer (sha E) n) at h
  rw [mw_quotient_cardinality E hn] at h
  exact h

theorem selmer_pos {n : ℕ} (hn : 0 < n) : 0 < sel E n := by
  rw [selmer_card_eq E hn]
  exact Nat.mul_pos (Nat.mul_pos (pow_pos hn _) (t_pos E hn)) (s_pos E hn)

/-- Kummer → Selmer: `n^r · #E(ℚ)[n]` divide `#Sel_n`. -/
theorem mw_dvd_selmer {n : ℕ} (hn : 0 < n) : n ^ r E * t E n ∣ sel E n :=
  ⟨s E n, selmer_card_eq E hn⟩

/-- Cota superior: `n^r · #E(ℚ)[n] ≤ #Sel_n`. -/
theorem mw_le_selmer {n : ℕ} (hn : 0 < n) : n ^ r E * t E n ≤ sel E n :=
  Nat.le_of_dvd (selmer_pos E hn) (mw_dvd_selmer E hn)

/-- Cota do posto: `n^r ≤ #Sel_n`. -/
theorem pow_rank_le_selmer {n : ℕ} (hn : 0 < n) : n ^ r E ≤ sel E n :=
  le_trans (Nat.le_mul_of_pos_right _ (t_pos E hn)) (mw_le_selmer E hn)

/-- Forma logarítmica: `r ≤ log_n #Sel_n` para `n ≥ 2`. -/
theorem rank_le_log_selmer {n : ℕ} (hn : 2 ≤ n) : r E ≤ Nat.log n (sel E n) :=
  Nat.le_log_of_pow_le (by omega) (pow_rank_le_selmer E (by omega))

/-- Critério de posto alto excluído: se `#Sel_n < n^(k+1) · #E(ℚ)[n]` então `r ≤ k`. -/
theorem rank_le_of_selmer_lt {n k : ℕ} (hn : 2 ≤ n) (h : sel E n < n ^ (k + 1) * t E n) :
    r E ≤ k := by
  by_contra hk
  push_neg at hk
  have h1 : n ^ (k + 1) ≤ n ^ r E := Nat.pow_le_pow_right (by omega) hk
  have h2 : n ^ (k + 1) * t E n ≤ n ^ r E * t E n := Nat.mul_le_mul_right _ h1
  exact absurd (lt_of_le_of_lt (le_trans h2 (mw_le_selmer E (by omega))) h) (lt_irrefl _)

/-- Posto ≤ 1 por Selmer: `#Sel_n < n² · #E(ℚ)[n]`. -/
theorem rank_le_one_of_selmer_lt {n : ℕ} (hn : 2 ≤ n) (h : sel E n < n ^ 2 * t E n) :
    r E ≤ 1 :=
  rank_le_of_selmer_lt E hn h

/-- O defeito exato: Selmer coincide com a parte de Mordell–Weil sse `Ш[n]` é trivial.
É a refutação do atalho "Selmer finito ⇒ igualdade de posto". -/
theorem selmer_exact_iff_sha_trivial {n : ℕ} (hn : 0 < n) :
    sel E n = n ^ r E * t E n ↔ s E n = 1 := by
  rw [selmer_card_eq E hn]
  have ha : 0 < n ^ r E * t E n := Nat.mul_pos (pow_pos hn _) (t_pos E hn)
  constructor
  · intro h
    have : (n ^ r E * t E n) * s E n = (n ^ r E * t E n) * 1 := by rw [mul_one]; exact h
    exact Nat.eq_of_mul_eq_mul_left ha this
  · intro h; rw [h, mul_one]

/-- Com `Ш[n]` trivial, Selmer determina o posto exatamente: `n^r = #Sel_n / #E(ℚ)[n]`. -/
theorem pow_rank_eq_of_sha_trivial {n : ℕ} (hn : 0 < n) (h : s E n = 1) :
    n ^ r E = sel E n / t E n := by
  rw [(selmer_exact_iff_sha_trivial E hn).mpr h, Nat.mul_div_cancel _ (t_pos E hn)]

/-- `#Sel_n = #E(ℚ)[n]` (n ≥ 2) força posto 0 e `Ш[n]` trivial. -/
theorem rank_zero_of_selmer_eq_torsion {n : ℕ} (hn : 2 ≤ n) (h : sel E n = t E n) :
    r E = 0 ∧ s E n = 1 := by
  have hn0 : 0 < n := by omega
  have ht := t_pos E hn0
  rw [selmer_card_eq E hn0] at h
  have h' : t E n * (n ^ r E * s E n) = t E n * 1 := by
    rw [mul_one]; calc t E n * (n ^ r E * s E n) = (n ^ r E * t E n) * s E n := by ring
      _ = t E n := h
  have hprod := Nat.eq_of_mul_eq_mul_left ht h'
  have hp : n ^ r E = 1 := Nat.eq_one_of_mul_eq_one_right hprod
  have hs : s E n = 1 := Nat.eq_one_of_mul_eq_one_left hprod
  refine ⟨?_, hs⟩
  by_contra hr
  have : n ^ 1 ≤ n ^ r E := Nat.pow_le_pow_right hn0 (Nat.one_le_iff_ne_zero.mpr hr)
  rw [pow_one, hp] at this
  omega

/-- Ponte com B6 no modelo do kernel (`modeloCompleto`): basta, para cada curva de posto analítico
`≤ 1`, a cota inferior `an ≤ r` e o Selmer pequeno `#Sel_n < n^(an+1)·#E(ℚ)[n]` para algum `n ≥ 2`.
A segunda hipótese falha em curvas com Ш[n] grande; esta ponte não fecha B6. -/
theorem ponteB6_of_selmer_and_lower
    (h : ∀ E : CurvaQ, postoAnalitico E ≤ 1 →
      postoAnalitico E ≤ (postoMW E.1).toNat ∧
      ∃ n, 2 ≤ n ∧ (haveI := E.2; sel E.1 n < n ^ (postoAnalitico E + 1) * t E.1 n)) :
    ATK.Termos.BSD.ponteB6 ATK.BSDRefinada.modeloCompleto := by
  intro E hE
  obtain ⟨hlow, n, hn, hsel⟩ := h E hE
  haveI := E.2
  have hup := rank_le_of_selmer_lt E.1 hn hsel
  exact le_antisymm hup hlow

#print axioms selmer_card_eq
#print axioms mw_dvd_selmer
#print axioms mw_le_selmer
#print axioms pow_rank_le_selmer
#print axioms rank_le_log_selmer
#print axioms rank_le_of_selmer_lt
#print axioms rank_le_one_of_selmer_lt
#print axioms selmer_exact_iff_sha_trivial
#print axioms pow_rank_eq_of_sha_trivial
#print axioms rank_zero_of_selmer_eq_torsion
#print axioms ponteB6_of_selmer_and_lower
end ATK.BSDSelmerRankBound

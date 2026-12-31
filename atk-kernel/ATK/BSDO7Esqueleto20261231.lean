import ATK.BSDSelmerRankBound20261231
import ATK.BSDRefinada

-- Serve a: bsdO7 (Ш finito e fórmula refinada). Esqueleto: só o que falta. Não é baixa.

/-! # Esqueleto de O7 (BSD refinada) — o que falta

`FormulaRefinada E = Finite Ш(E) ∧ ∃ Lc, L^{(r)}(E,1)/r! = Ω·Reg·∏c_p·#Ш / #tors²`.

Já no kernel: Selmer finito (`finite_elliptic_selmer`), fatoração `#Sel_n = n^r·#E(ℚ)[n]·#Ш[n]`
(`selmer_card_eq`, #511), `Finite Ш ↔ ∃ M, ∀ k, B_k ≤ M` (`sha_uniform_B_residual`).

Novo aqui:
* `sha_finite_iff_selmer_growth`: `Ш` finito ⇔ existe `M` com
  `#Sel_{n_k} ≤ M · n_k^r · #E(ℚ)[n_k]` para toda escala `n_k` (critério só em Selmer, torção e posto);
* `card_sha_eq_zero_iff`: `Nat.card Ш = 0 ⇔ Ш infinito` (zero tipado: sem o conjunto `Finite Ш`, a
  fórmula leria `#Ш = 0` como valor e não como divergência);
* `formulaRefinada_iff`: O7 para `E` ⇔ (crescimento de Selmer limitado) ∧ (identidade do coeficiente líder);
* `O7_iff`: `RefinedOpen modeloCompleto` ⇔ as duas partes para toda curva elíptica.
O que falta (residual exato): `SelmerGrowthBounded E` e `LeadingCoefficientIdentity E` para toda `E`. -/

open Classical WeierstrassCurve
namespace ATK.BSDO7Esqueleto
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient ATK.FiniteTorsionLayers ATK.LigacaoBSD
open ATK.BSDSelmerRankBound ATK.BSDShaLCMExhaustion ATK.BSDEllipticSelmerUnconditional
open ATK.BSDInvariantes

/-- Crescimento de Selmer limitado pela parte de Mordell–Weil, em todas as escalas. -/
def SelmerGrowthBounded (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  ∃ M : ℕ, ∀ k, sel E (scale k) ≤ M * (scale k ^ r E * t E (scale k))

/-- A identidade do coeficiente líder (a parte analítica de O7). -/
def LeadingCoefficientIdentity (E : WeierstrassCurve ℚ) : Prop :=
  ∃ Lc : ATK.L4Base.LFunctionContinued E,
    coefLider Lc = ((periodo E * regulador E * tamagawa E * Nat.card (sha E) /
      (ordemTorsao E : ℝ) ^ 2 : ℝ) : ℂ)

theorem B_sha_eq_s (E : WeierstrassCurve ℚ) [E.IsElliptic] (k : ℕ) :
    B (sha E) k = s E (scale k) := rfl

/-- Ш finito ⇔ crescimento de Selmer limitado. -/
theorem sha_finite_iff_selmer_growth (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Finite (sha E) ↔ SelmerGrowthBounded E := by
  rw [sha_uniform_B_residual E]
  unfold SelmerGrowthBounded
  have key : ∀ M k, s E (scale k) ≤ M ↔
      sel E (scale k) ≤ M * (scale k ^ r E * t E (scale k)) := by
    intro M k
    have hn := scale_pos k
    have ha : 0 < scale k ^ r E * t E (scale k) := Nat.mul_pos (pow_pos hn _) (t_pos E hn)
    rw [selmer_card_eq E hn, mul_comm M]
    exact (Nat.mul_le_mul_left_iff ha).symm
  constructor
  · rintro ⟨M, hM⟩; exact ⟨M, fun k => (key M k).mp (B_sha_eq_s E k ▸ hM k)⟩
  · rintro ⟨M, hM⟩; exact ⟨M, fun k => (B_sha_eq_s E k).symm ▸ (key M k).mpr (hM k)⟩

/-- Zero tipado: `#Ш = 0` exatamente quando `Ш` é infinito. Aqui `#Ш = 0` é a convenção de
`Nat.card` para tipos infinitos, não uma afirmação aritmética: não diz que `Ш` infinito é vazio. -/
theorem card_sha_eq_zero_iff (E : WeierstrassCurve ℚ) :
    Nat.card (sha E) = 0 ↔ Infinite (sha E) := by
  rw [Nat.card_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (not_isEmpty_of_nonempty _)
    · exact h
  · exact Or.inr

/-- O7 para uma curva ⇔ crescimento de Selmer limitado ∧ identidade do coeficiente líder. -/
theorem formulaRefinada_iff (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    FormulaRefinada E ↔ SelmerGrowthBounded E ∧ LeadingCoefficientIdentity E := by
  unfold FormulaRefinada LeadingCoefficientIdentity
  rw [sha_finite_iff_selmer_growth]

/-- O7 no modelo do kernel ⇔ as duas partes para toda curva elíptica sobre ℚ. -/
theorem O7_iff :
    ATK.Conditional.BSD.RefinedOpen modeloCompleto ↔
      ∀ E : CurvaQ, (haveI := E.2; SelmerGrowthBounded E.1) ∧ LeadingCoefficientIdentity E.1 := by
  constructor
  · intro h E
    haveI := E.2
    exact (formulaRefinada_iff E.1).mp (h E)
  · intro h E
    haveI := E.2
    exact (formulaRefinada_iff E.1).mpr (h E)

#print axioms sha_finite_iff_selmer_growth
#print axioms card_sha_eq_zero_iff
#print axioms formulaRefinada_iff
#print axioms O7_iff
end ATK.BSDO7Esqueleto

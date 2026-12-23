import ATK.FreyBeal
import ATK.MordellWeilGeral
import Mathlib.NumberTheory.FLT.Basic

/-!
# ATK — Ponte Frey–Mordell–Weil: FLT/Beal e Mordell–Weil numa equação

Pedido do titular (23/12/2026): juntar Mordell–Weil e FLT num objeto só. O objeto é a curva de
Frey–Hellegouarch `E_{A,B} : y² = x(x − A)(x + B)` de `ATK.FreyBeal` (definição, `Δ` e
`IsElliptic` já estão lá). Este arquivo junta a ela, sem hipótese:

* **Mordell–Weil** (`ATK.MordellWeilGeral.mordellWeil_fg`, já no kernel): `E_{A,B}(ℚ)` é
  finitamente gerado;
* **torção 2 completa como grupo** (`dois_torsao_completa`): `(0,0)`, `(A,0)`, `(−B,0)` são três
  pontos distintos, não nulos, de ordem 2 (em `ATK.FreyBeal` só se provou que estão na curva).

`equacao_frey_mw` (FLT, `ℤ`) e `equacao_frey_beal_mw` (Beal, `ℕ`) dizem: toda solução não trivial
produz uma curva elíptica sobre `ℚ` com discriminante explícito, grupo de pontos finitamente gerado
e `(ℤ/2)² ⊆ E(ℚ)`. O passo que falta para a contradição (FLT) é Ribet + Wiles–Taylor; no residual de
Beal (`mdc ≤ 2`) nem esse passo se aplica (ver `ATK.FreyBeal`).
-/

namespace ATK.PonteFreyMW

open WeierstrassCurve WeierstrassCurve.Affine ATK.FreyBeal

section Torsao

variable {A B : ℚ} [(frey A B).IsElliptic]

theorem nonsingular_de_eq {x : ℚ} (hx : x * (x - A) * (x + B) = 0) :
    (frey A B).toAffine.Nonsingular x 0 :=
  equation_iff_nonsingular.mp ((frey_equation_iff A B x 0).mpr (by rw [hx]; ring))

/-- Os três pontos de ordem 2 de `E_{A,B}`. -/
noncomputable def T₀ : (frey A B).toAffine.Point := .some 0 0 (nonsingular_de_eq (by ring))
noncomputable def TA : (frey A B).toAffine.Point := .some A 0 (nonsingular_de_eq (by ring))
noncomputable def TB : (frey A B).toAffine.Point := .some (-B) 0 (nonsingular_de_eq (by ring))

omit [(frey A B).IsElliptic] in
theorem negY_zero (x : ℚ) : (frey A B).toAffine.negY x 0 = 0 := by
  simp [Affine.negY, frey]

theorem two_smul_T₀ : (2 : ℕ) • (T₀ : (frey A B).toAffine.Point) = 0 := by
  rw [two_nsmul, T₀]; exact Point.add_self_of_Y_eq (negY_zero 0).symm
theorem two_smul_TA : (2 : ℕ) • (TA : (frey A B).toAffine.Point) = 0 := by
  rw [two_nsmul, TA]; exact Point.add_self_of_Y_eq (negY_zero A).symm
theorem two_smul_TB : (2 : ℕ) • (TB : (frey A B).toAffine.Point) = 0 := by
  rw [two_nsmul, TB]; exact Point.add_self_of_Y_eq (negY_zero (-B)).symm

/-- **Torção 2 completa**: três pontos distintos, não nulos, de ordem 2. -/
theorem dois_torsao_completa (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) :
    (T₀ : (frey A B).toAffine.Point) ≠ 0 ∧ (TA : (frey A B).toAffine.Point) ≠ 0 ∧
    (TB : (frey A B).toAffine.Point) ≠ 0 ∧
    (T₀ : (frey A B).toAffine.Point) ≠ TA ∧ (T₀ : (frey A B).toAffine.Point) ≠ TB ∧
    (TA : (frey A B).toAffine.Point) ≠ TB ∧
    (2 : ℕ) • (T₀ : (frey A B).toAffine.Point) = 0 ∧ (2 : ℕ) • (TA : (frey A B).toAffine.Point) = 0 ∧
    (2 : ℕ) • (TB : (frey A B).toAffine.Point) = 0 := by
  refine ⟨by simp [T₀], by simp [TA], by simp [TB], ?_, ?_, ?_, two_smul_T₀, two_smul_TA,
    two_smul_TB⟩
  · simp only [T₀, TA, ne_eq, Point.some.injEq, and_true]; exact fun h => hA h.symm
  · simp only [T₀, TB, ne_eq, Point.some.injEq, and_true]; intro h; exact hB (by linarith)
  · simp only [TA, TB, ne_eq, Point.some.injEq, and_true]; intro h; exact hAB (by linarith)

end Torsao

/-- A conclusão comum: curva elíptica, `Δ`, Mordell–Weil e torção 2 completa. -/
theorem frey_mw {A B : ℚ} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) :
    (frey A B).IsElliptic ∧ (frey A B).Δ = 16 * (A * B * (A + B)) ^ 2 ∧
      AddGroup.FG (frey A B).toAffine.Point ∧
      ∃ P Q R : (frey A B).toAffine.Point, P ≠ 0 ∧ Q ≠ 0 ∧ R ≠ 0 ∧ P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧
        (2 : ℕ) • P = 0 ∧ (2 : ℕ) • Q = 0 ∧ (2 : ℕ) • R = 0 := by
  haveI := frey_isElliptic hA hB hAB
  exact ⟨this, frey_Δ A B, ATK.MordellWeilGeral.mordellWeil_fg _, T₀, TA, TB,
    dois_torsao_completa hA hB hAB⟩

/-- **A equação única Frey–Mordell–Weil (FLT)**: toda solução `aⁿ + bⁿ = cⁿ` com `abc ≠ 0` dá
`E = E_{aⁿ,bⁿ}` elíptica sobre `ℚ`, `Δ = 16 (aⁿbⁿcⁿ)²`, `E(ℚ)` finitamente gerado e `(ℤ/2)² ⊆ E(ℚ)`. -/
theorem equacao_frey_mw {n : ℕ} {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a ^ n + b ^ n = c ^ n) :
    (frey ((a : ℚ) ^ n) ((b : ℚ) ^ n)).IsElliptic ∧
      (frey ((a : ℚ) ^ n) ((b : ℚ) ^ n)).Δ = 16 * ((a : ℚ) ^ n * (b : ℚ) ^ n * (c : ℚ) ^ n) ^ 2 ∧
      AddGroup.FG (frey ((a : ℚ) ^ n) ((b : ℚ) ^ n)).toAffine.Point ∧
      ∃ P Q R : (frey ((a : ℚ) ^ n) ((b : ℚ) ^ n)).toAffine.Point, P ≠ 0 ∧ Q ≠ 0 ∧ R ≠ 0 ∧
        P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧ (2 : ℕ) • P = 0 ∧ (2 : ℕ) • Q = 0 ∧ (2 : ℕ) • R = 0 := by
  have hq : (a : ℚ) ^ n + (b : ℚ) ^ n = (c : ℚ) ^ n := by exact_mod_cast h
  have := frey_mw (A := (a : ℚ) ^ n) (B := (b : ℚ) ^ n) (pow_ne_zero _ (by exact_mod_cast ha))
    (pow_ne_zero _ (by exact_mod_cast hb)) (by rw [hq]; exact pow_ne_zero _ (by exact_mod_cast hc))
  rw [hq] at this
  exact this

/-- **A mesma equação para Beal**: `aˣ + bʸ = cᶻ` com `a, b > 0`. -/
theorem equacao_frey_beal_mw {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ x + b ^ y = c ^ z) :
    (freyBeal a b x y).IsElliptic ∧
      (freyBeal a b x y).Δ = 16 * ((a : ℚ) ^ x * (b : ℚ) ^ y * (c : ℚ) ^ z) ^ 2 ∧
      AddGroup.FG (freyBeal a b x y).toAffine.Point ∧
      ∃ P Q R : (freyBeal a b x y).toAffine.Point, P ≠ 0 ∧ Q ≠ 0 ∧ R ≠ 0 ∧ P ≠ Q ∧ P ≠ R ∧
        Q ≠ R ∧ (2 : ℕ) • P = 0 ∧ (2 : ℕ) • Q = 0 ∧ (2 : ℕ) • R = 0 := by
  have hA : (0 : ℚ) < (a : ℚ) ^ x := pow_pos (by exact_mod_cast ha) x
  have hB : (0 : ℚ) < (b : ℚ) ^ y := pow_pos (by exact_mod_cast hb) y
  have hq : (a : ℚ) ^ x + (b : ℚ) ^ y = (c : ℚ) ^ z := by exact_mod_cast h
  have := frey_mw hA.ne' hB.ne' (add_pos hA hB).ne'
  rw [hq] at this
  exact this

end ATK.PonteFreyMW

#print axioms ATK.PonteFreyMW.equacao_frey_mw
#print axioms ATK.PonteFreyMW.equacao_frey_beal_mw

import ATK.OrientedZero
import Mathlib.Order.Basic
import Mathlib.Algebra.Order.Ring.Int

/-!
# Condicional — Birch e Swinnerton-Dyer

A Mathlib tem curvas de Weierstrass, mas não a função L de E nem o posto de Mordell–Weil;
o enunciado é relativo a um `BSDModel` (fidelidade: PARAMÉTRICA).

Forma condicional:

  `GrossZagierKolyvagin M → RankOpen M → RefinedOpen M → BSDFull M`

* `GrossZagierKolyvagin` (PONTE; Gross–Zagier 1986, Kolyvagin 1988–89, modularidade
  Wiles/BCDT 2001): posto analítico ≤ 1 ⇒ posto = posto analítico.
* `RankOpen` (ABERTA): o mesmo para posto analítico ≥ 2.
* `RefinedOpen` (ABERTA): Ш finito e a fórmula do termo líder, para toda E/ℚ.
  O `ATK.BSD.sha_recovery` só isola #Ш **supondo** essa fórmula.

O terminal do `m-core-bsd` exige ligar dados genuínos de curvas elípticas antes; este
arquivo deixa essa ligação explícita como os campos do modelo.
-/

namespace ATK.Conditional.BSD

universe u

/-- Interface: curvas elípticas sobre ℚ com posto algébrico e analítico. -/
structure BSDModel where
  Curve : Type u
  /-- posto de Mordell–Weil de E(ℚ) -/
  rank : Curve → ℕ
  /-- ord_{s=1} L(E, s) -/
  analyticRank : Curve → ℕ
  /-- Ш(E) finito e L^{(r)}(E,1)/r! = Ω · Reg · ∏ c_p · #Ш / #tors² -/
  RefinedFormula : Curve → Prop

/-- Parte de posto do enunciado. -/
def BSDRank (M : BSDModel.{u}) : Prop :=
  ∀ E, M.analyticRank E = M.rank E

/-- Parte de posto do enunciado. -/
def BSDRankQ (M : BSDModel.{u}) : Prop :=
  ∀ E, ATK.OrientedZero.QualifiedZero .arithmeticRank ((M.analyticRank E : ℤ) - (M.rank E : ℤ))

/-- Enunciado-alvo completo (posto + fórmula refinada). -/
def BSDFull (M : BSDModel.{u}) : Prop :=
  BSDRank M ∧ ∀ E, M.RefinedFormula E

/-- PONTE: Gross–Zagier–Kolyvagin. -/
def GrossZagierKolyvagin (M : BSDModel.{u}) : Prop :=
  ∀ E, M.analyticRank E ≤ 1 → M.rank E = M.analyticRank E

/-- HIPÓTESE ABERTA: posto analítico ≥ 2. -/
def RankOpen (M : BSDModel.{u}) : Prop :=
  ∀ E, 2 ≤ M.analyticRank E → M.rank E = M.analyticRank E

/-- HIPÓTESE ABERTA: posto analítico ≥ 2. -/
def RankOpenQ (M : BSDModel.{u}) : Prop :=
  ∀ E, 2 ≤ M.analyticRank E → ATK.OrientedZero.QualifiedZero .arithmeticRank ((M.rank E : ℤ) - (M.analyticRank E : ℤ))

/-- Integer lattice rigidity: the strict unit absolute-gap criterion is exactly equality. -/
theorem absRankGap_lt_one_iff (a b : ℕ) :
    |(a : ℤ) - (b : ℤ)| < 1 ↔ a = b := by
  rw [abs_lt]
  omega

/-- Fidelity to the original universal rank equation. -/
theorem bsdRank_iff_eq (M : BSDModel.{u}) :
    BSDRankQ M ↔ ∀ E, M.analyticRank E = M.rank E := by
  unfold BSDRankQ
  simp only [ATK.OrientedZero.qualified_iff, sub_eq_zero, Int.ofNat_inj]

/-- Fidelity to the original residual rank equation. -/
theorem rankOpen_iff_eq (M : BSDModel.{u}) :
    RankOpenQ M ↔ ∀ E, 2 ≤ M.analyticRank E → M.rank E = M.analyticRank E := by
  unfold RankOpenQ
  simp only [ATK.OrientedZero.qualified_iff, sub_eq_zero, Int.ofNat_inj]

/-- HIPÓTESE ABERTA: fórmula refinada. -/
def RefinedOpen (M : BSDModel.{u}) : Prop :=
  ∀ E, M.RefinedFormula E

theorem bsd_rank_conditional {M : BSDModel.{u}}
    (hBridge : GrossZagierKolyvagin M) (hOpen : RankOpen M) : BSDRank M := by
  intro E
  by_cases h : M.analyticRank E ≤ 1
  · exact (hBridge E h).symm
  · exact (hOpen E (by omega)).symm

theorem bsd_rank_conditionalQ {M : BSDModel.{u}}
    (hBridge : GrossZagierKolyvagin M) (hOpen : RankOpenQ M) : BSDRankQ M := by
  rw [bsdRank_iff_eq]
  rw [rankOpen_iff_eq] at hOpen
  intro E
  by_cases h : M.analyticRank E ≤ 1
  · exact (hBridge E h).symm
  · exact (hOpen E (by omega)).symm

/-- **Condicional BSD.** -/
theorem bsd_conditional {M : BSDModel.{u}}
    (hBridge : GrossZagierKolyvagin M) (hRank : RankOpen M) (hRefined : RefinedOpen M) :
    BSDFull M :=
  ⟨bsd_rank_conditional hBridge hRank, hRefined⟩

end ATK.Conditional.BSD

#print axioms ATK.Conditional.BSD.absRankGap_lt_one_iff
#print axioms ATK.Conditional.BSD.bsdRank_iff_eq
#print axioms ATK.Conditional.BSD.rankOpen_iff_eq
#print axioms ATK.Conditional.BSD.bsd_rank_conditional
#print axioms ATK.Conditional.BSD.bsd_conditional

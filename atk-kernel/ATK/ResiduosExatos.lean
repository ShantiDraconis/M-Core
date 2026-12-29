import ATK.ResidualResolution
import ATK.Conditional.Hodge
import ATK.Conditional.BSD
import ATK.Conditional.PvsNP
import ATK.Conditional.Beal

/-!
# Resíduos exatos: o núcleo de cada problema, nas duas polaridades

Aplicação de `ATK.ClosureLinks.residual_equiv` / `residualResolution` / `transferOutcome` às definições reais
de `ATK.Conditional.*` (válidas em todo modelo, inclusive o genuíno; nenhum modelo de brinquedo aqui).

Para cada problema, uma decomposição demonstrada `P ↔ C ∧ R` ou equivalência `P ↔ R`: com a parte comum `C`
(ponte publicada) demonstrada, resolver o resíduo `R` — por prova **ou** por refutação — resolve o enunciado `P`.
Isso mostra também que o resíduo é **necessário**, não só suficiente: o núcleo não encolhe por essas pontes.

* Hodge: `HodgeConjecture M ↔ KnownCases M ∧ MiddleCodimension M` (B5 ∧ O5), puro casamento de casos.
* BSD: `BSDFull M ↔ GrossZagierKolyvagin M ∧ (RankOpen M ∧ RefinedOpen M)` (B6 ∧ O6 ∧ O7).
* P vs NP: `PneNP M ↔ SATNotInP M SAT` dado Cook–Levin (já no kernel: `pneNP_iff_sat_not_in_P`).
* Beal: `BealConjecture ↔ GCDLowerBoundSmallExponents` dado Fermat (via `exponent_gcd_le_two`).

Riemann (`ATK.NecessidadeRH.rh_iff_DN`, sem hipóteses) e Navier–Stokes ficam fora deste arquivo para não puxar a
cadeia pesada de `NecessidadeRH` para o build da auditoria direta; a transferência de RH é
`transferOutcome rh_iff_DN.symm`.
-/

namespace ATK.ResiduosExatos

open ATK.ClosureLinks

universe u v

section Hodge
open ATK.Conditional.Hodge

/-- **Hodge = pontas ∧ meio**, em qualquer modelo: as codimensões `p ≤ 1 ∨ dim ≤ p + 1` e
`2 ≤ p ∧ p + 2 ≤ dim` cobrem todos os casos. -/
theorem hodge_iff_pontas_e_meio (M : HodgeModel.{u, v}) :
    HodgeConjecture M ↔ KnownCases M ∧ MiddleCodimension M := by
  constructor
  · intro h
    exact ⟨fun X hX p α _ hα => h X hX p α hα, fun X hX p α _ _ hα => h X hX p α hα⟩
  · rintro ⟨hK, hM⟩ X hX p α hα
    by_cases hp : p ≤ 1 ∨ M.dim X ≤ p + 1
    · exact hK X hX p α hp hα
    · exact hM X hX p α (by omega) (by omega) hα

/-- **Hodge = pontas ∧ meio**, em qualquer modelo: as codimensões `p ≤ 1 ∨ dim ≤ p + 1` e
`2 ≤ p ∧ p + 2 ≤ dim` cobrem todos os casos. -/
theorem hodge_iff_pontas_e_meioQ (M : HodgeModel.{u, v}) :
    HodgeConjectureQ M ↔ KnownCases M ∧ MiddleCodimensionQ M := by
  constructor
  · intro h
    have hc := (hodgeClassical_iff M).mp h
    exact ⟨fun X hX p α _ hα => hc X hX p α hα, (middleClassical_iff M).mpr (fun X hX p α _ _ hα => hc X hX p α hα)⟩
  · rintro ⟨hK, hM⟩
    exact hodge_conditionalQ hK hM

/-- **Resíduo exato de Hodge**: com B5 (casos conhecidos), Hodge ⟺ O5 (codimensão do meio). -/
theorem hodge_residuo {M : HodgeModel.{u, v}} (hB5 : KnownCases M) :
    HodgeConjecture M ↔ MiddleCodimension M :=
  residual_equiv (hodge_iff_pontas_e_meio M) hB5

/-- Prova ou refutação de O5 vira prova ou refutação de Hodge. -/
def hodge_resolucao {M : HodgeModel.{u, v}} (hB5 : KnownCases M)
    (w : Outcome (MiddleCodimension M)) : Outcome (HodgeConjecture M) :=
  residualResolution (hodge_iff_pontas_e_meio M) hB5 w

end Hodge

section BSD
open ATK.Conditional.BSD

/-- **BSD-posto = GZK ∧ posto ≥ 2**, em qualquer modelo. -/
theorem bsdRank_iff (M : BSDModel.{u}) :
    BSDRank M ↔ GrossZagierKolyvagin M ∧ RankOpen M := by
  constructor
  · intro h
    exact ⟨fun E _ => (h E).symm, fun E _ => (h E).symm⟩
  · rintro ⟨hG, hR⟩
    exact bsd_rank_conditional hG hR

/-- **BSD-posto = GZK ∧ posto ≥ 2**, em qualquer modelo. -/
theorem bsdRank_iffQ (M : BSDModel.{u}) :
    BSDRankQ M ↔ GrossZagierKolyvagin M ∧ RankOpenQ M := by
  constructor
  · intro h
    have he := (bsdRank_iff_eq M).mp h
    exact ⟨fun E _ => (he E).symm, (rankOpen_iff_eq M).mpr (fun E _ => (he E).symm)⟩
  · rintro ⟨hG, hR⟩
    exact bsd_rank_conditionalQ hG hR

/-- **BSD completo = GZK ∧ (posto ≥ 2 ∧ fórmula refinada).** -/
theorem bsdFull_iff (M : BSDModel.{u}) :
    BSDFull M ↔ GrossZagierKolyvagin M ∧ (RankOpen M ∧ RefinedOpen M) := by
  unfold BSDFull RefinedOpen
  exact ⟨fun h => ⟨((bsdRank_iff M).mp h.1).1, ((bsdRank_iff M).mp h.1).2, h.2⟩,
    fun h => ⟨(bsdRank_iff M).mpr ⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- **Resíduo exato de BSD**: com B6 (Gross–Zagier–Kolyvagin), BSD ⟺ O6 ∧ O7. -/
theorem bsd_residuo {M : BSDModel.{u}} (hB6 : GrossZagierKolyvagin M) :
    BSDFull M ↔ RankOpen M ∧ RefinedOpen M :=
  residual_equiv (bsdFull_iff M) hB6

/-- Resoluções de O6 e de O7 (cada uma por prova ou refutação) compõem a resolução de BSD. -/
def bsd_resolucao {M : BSDModel.{u}} (hB6 : GrossZagierKolyvagin M)
    (w6 : Outcome (RankOpen M)) (w7 : Outcome (RefinedOpen M)) : Outcome (BSDFull M) :=
  residualResolution (bsdFull_iff M) hB6 (conjunctionResolution w6 w7)

end BSD

section PvsNP
open ATK.Conditional.PvsNP

/-- **Resíduo exato de P vs NP**: com Cook–Levin (B4, no kernel), P ≠ NP ⟺ SAT ∉ P (O4). -/
def pnp_resolucao {M : ComplexityModel.{u}} {SAT : M.Lang} (hB4 : CookLevin M SAT)
    (w : Outcome (SATNotInP M SAT)) : Outcome (PneNP M) :=
  transferOutcome (pneNP_iff_sat_not_in_P hB4).symm w

end PvsNP

section Beal
open ATK.Conditional.Beal

/-- **Resíduo exato de Beal**: com Fermat, Beal ⟺ a forma gcd só para gcd(x, y, z) ≤ 2. -/
theorem beal_residuo (hFLT : FermatLastTheorem) :
    BealConjecture ↔ GCDLowerBoundSmallExponents := by
  rw [beal_iff_gcdLowerBound]
  constructor
  · intro h a b c x y z ha hb hc hx hy hz _ he
    exact h a b c x y z ha hb hc hx hy hz he
  · intro h a b c x y z ha hb hc hx hy hz he
    exact h a b c x y z ha hb hc hx hy hz (exponent_gcd_le_two hFLT ha.ne' hb.ne' hc.ne' he) he

/-- Prova ou refutação do resíduo vira prova ou refutação de Beal. -/
def beal_resolucao (hFLT : FermatLastTheorem) (w : Outcome GCDLowerBoundSmallExponents) :
    Outcome BealConjecture :=
  transferOutcome (beal_residuo hFLT).symm w

end Beal

end ATK.ResiduosExatos

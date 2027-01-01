import ATK.Termos
import ATK.LigacaoNS
import ATK.BSDPortoes
import ATK.ResiduoYM
import ATK.HodgeOfficialResidual

-- Serve a: as 11 folhas. Correspondência produtor nativo ↔ enunciado original, num só lugar. Sem baixa.

/-! # Correspondência das 11 folhas com os enunciados originais

Cada linha cita o teorema do kernel que liga a folha ao enunciado original (nenhum é reescrito aqui):

| folha | relação provada | teorema |
|---|---|---|
| RH | produtor ⇔ `RiemannHypothesis` (Mathlib) | `ATK.Termos.RH.exato` |
| Beal | produtor ⇔ `BealConjecture` | `ATK.Termos.Beal.exato` |
| P vs NP O4 | sob B4 (Cook–Levin): produtor ⇔ P ≠ NP no modelo | `ATK.Termos.PNP.exato` |
| NS O3 | B3 ∧ O3 ⇒ enunciado (A) oficial (Schwartz, div 0, todo ν > 0) | `ATK.Termos.NS.fecha_oficial`, `clayA_iff` |
| BSD B6, O6 | `BSDClay ⇔ B6 ∧ O6` | `ATK.BSDPortoes.clay_iff` |
| BSD O7 | `BSDFull ⇔ BSDClay ∧ BSDRefinada` | `ATK.BSDPortoes.full_iff` |
| YM B7, O8 | sob OS nos dois sentidos: `ClayYM ⇔ O8` | `ym_iff_O8` |
| Hodge B5, O5 | no modelo `C` coerente: B5, O5 ⇔ classes de Hodge algébricas nas faixas | `knownCases_iff_nonzero_remaining`, `middleCodimension_iff_nonzero_remaining` |

Exatas sem hipótese: RH, Beal, BSD (como conjunção das três). Exatas sob ponte: P vs NP (B4), YM (OS ⇔).
Só suficiente: NS (B3 ∧ O3 ⇒ A; a volta O3 ⇐ A não está no kernel). Hodge: exata no modelo `C`, mas o modelo
não é a cohomologia singular de variedades complexas (Mathlib do pino não a tem; B5 BLOQUEADO_COM_MOTIVO).
-/

namespace ATK.Correspondencia11
open ATK.Conditional

theorem rh : ATK.Termos.RH.produtor ↔ RiemannHypothesis := ATK.Termos.RH.exato
theorem beal : ATK.Termos.Beal.produtor ↔ Beal.BealConjecture := ATK.Termos.Beal.exato
theorem pnp {M : PvsNP.ComplexityModel.{0}} {s : M.Lang} (hb : ATK.Termos.PNP.ponteB4 M s) :
    ATK.Termos.PNP.produtorO4 M s ↔ PvsNP.PneNP M := ATK.Termos.PNP.exato hb
theorem bsd_clay (M : BSD.BSDModel.{0}) :
    ATK.BSDPortoes.BSDClay M ↔ BSD.GrossZagierKolyvagin M ∧ BSD.RankOpen M := ATK.BSDPortoes.clay_iff M
theorem bsd_full (M : BSD.BSDModel.{0}) : BSD.BSDFull M ↔ ATK.BSDPortoes.BSDClay M ∧ ATK.BSDPortoes.BSDRefinada M :=
  ATK.BSDPortoes.full_iff M

#print axioms rh
#print axioms beal
#print axioms pnp
#print axioms bsd_clay
end ATK.Correspondencia11

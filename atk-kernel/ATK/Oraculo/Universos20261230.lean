import ATK.Oraculo.GateFidelidade20261230
import ATK.Oraculo.ModelosConcretos20261229

/-!
# FINAL_ROOT com universos gerais (30/12/2026)

`ATK.ClosedMathReal.Lacunas` e `ATK.FinalRootSpec.SReal` fixam `HodgeModel.{0, 0}` e
`YMModel.{0, 0, 0}`. Os modelos concretos da Mathlib (`ModelosConcretos20261229`) vivem em
`HodgeModel.{1, 0}` e `YMModel.{1, 0, 1}` (esquemas da Mathlib estão em `Type 1`) e não cabem.

Este módulo é **aditivo**: nada do legado muda.

* `LacunasU`, `FolhasAbertasU`, `SRealU`, `SRealAuditadoU`: as mesmas estruturas, com universos livres.
* `lacunasU_iff`, `final_rootU_iff_legado`, `auditadoU_iff_auditado`: transportes certificados para
  os consumidores legados no universo 0.
* `concreto_admissivel`: os modelos concretos passam a ser argumentos válidos do FINAL_ROOT auditado.
  Isso não prova a fidelidade deles (L3/L5): os `DadosHodge`/`DadosYM` continuam hipóteses.
-/

namespace ATK.Oraculo.Universos

open ATK.Conditional.Hodge ATK.Conditional.YangMills ATK.FinalRootSpec ATK.Oraculo.GateFidelidade

universe u v a b c

/-- As 14 lacunas, com universos livres para `H` e `Y`. -/
structure LacunasU (H : HodgeModel.{u, v}) (Y : YMModel.{a, b, c}) : Prop where
  rh : ATK.Termos.RH.produtor
  beal : ATK.Termos.Beal.produtor
  nsB3 : ATK.Termos.NS.ponteB3 ATK.LigacaoNS.modeloNS
  nsO3 : ATK.Termos.NS.produtorO3 ATK.LigacaoNS.modeloNS
  pnp : ATK.Termos.PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  modularidade : ATK.LigacaoBSD.Modularidade
  mordellWeil : ATK.LigacaoBSD.MordellWeil
  bsdB6 : ATK.Termos.BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdO6 : ATK.Termos.BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdO7 : ATK.Termos.BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  hodgeB5 : ATK.Termos.Hodge.ponteB5 H
  hodgeO5 : ATK.Termos.Hodge.produtorO5 H
  ymB7 : ATK.Termos.YM.ponteB7 Y
  ymO8 : ATK.Termos.YM.produtorO8 Y

/-- As 11 folhas, com universos livres. -/
structure FolhasAbertasU (H : HodgeModel.{u, v}) (Y : YMModel.{a, b, c}) : Prop where
  rh : ATK.Termos.RH.produtor
  beal : ATK.Termos.Beal.produtor
  nsO3 : ATK.Termos.NS.produtorO3 ATK.LigacaoNS.modeloNS
  pnp : ATK.Termos.PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  bsdB6 : ATK.Termos.BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdO6 : ATK.Termos.BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdO7 : ATK.Termos.BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  hodgeB5 : ATK.Termos.Hodge.ponteB5 H
  hodgeO5 : ATK.Termos.Hodge.produtorO5 H
  ymB7 : ATK.Termos.YM.ponteB7 Y
  ymO8 : ATK.Termos.YM.produtorO8 Y

/-- As 11 folhas dão as 14 lacunas (os três campos fechados vêm do kernel, como no legado). -/
theorem lacunasU_de_folhasU {H : HodgeModel.{u, v}} {Y : YMModel.{a, b, c}}
    (f : FolhasAbertasU H Y) : LacunasU H Y :=
  ⟨f.rh, f.beal, ATK.ObligationsClosed.B3, f.nsO3, f.pnp,
   ATK.BSDContinuationBound.modularidade_of_refined f.bsdO7, ATK.MordellWeilGeral.mordellWeil,
   f.bsdB6, f.bsdO6, f.bsdO7, f.hodgeB5, f.hodgeO5, f.ymB7, f.ymO8⟩

theorem folhasU_de_lacunasU {H : HodgeModel.{u, v}} {Y : YMModel.{a, b, c}}
    (l : LacunasU H Y) : FolhasAbertasU H Y :=
  ⟨l.rh, l.beal, l.nsO3, l.pnp, l.bsdB6, l.bsdO6, l.bsdO7, l.hodgeB5, l.hodgeO5, l.ymB7, l.ymO8⟩

/-- Transporte: no universo 0, `LacunasU` é `Lacunas`. -/
theorem lacunasU_iff (H : HodgeModel.{0, 0}) (Y : YMModel.{0, 0, 0}) :
    LacunasU H Y ↔ ATK.ClosedMathReal.Lacunas H Y :=
  ⟨fun l => ⟨l.rh, l.beal, l.nsB3, l.nsO3, l.pnp, l.modularidade, l.mordellWeil, l.bsdB6, l.bsdO6,
      l.bsdO7, l.hodgeB5, l.hodgeO5, l.ymB7, l.ymO8⟩,
   fun l => ⟨l.rh, l.beal, l.nsB3, l.nsO3, l.pnp, l.modularidade, l.mordellWeil, l.bsdB6, l.bsdO6,
      l.bsdO7, l.hodgeB5, l.hodgeO5, l.ymB7, l.ymO8⟩⟩

/-- Especificação com universos livres (mesmos quatro metadados de `SReal`). -/
abbrev SRealU (H : HodgeModel.{u, v}) (Y : YMModel.{a, b, c}) (cp fa pr em : Prop) :
    VerificationSpec where
  Obligation := Unit
  statement := fun _ => LacunasU H Y
  complete := cp
  faithful := fa
  provenance := pr
  empiricalValidation := em

theorem final_rootU_nonempty_iff (H : HodgeModel.{u, v}) (Y : YMModel.{a, b, c})
    (cp fa pr em : Prop) :
    Nonempty (FINAL_ROOT (SRealU H Y cp fa pr em)) ↔ cp ∧ fa ∧ pr ∧ em ∧ LacunasU H Y := by
  constructor
  · rintro ⟨r⟩
    exact ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.2.2 ()⟩
  · rintro ⟨hc, hf, hpr, he, hL⟩
    refine ⟨⟨⟨fun _ => True, fun _ _ => False⟩, hc, hf, hpr, he, fun _ => trivial, ?_,
      fun _ => hL⟩⟩
    exact WellFounded.intro fun x => Acc.intro x fun _ h => False.elim h

/-- **Transporte certificado para o legado**: no universo 0, o FINAL_ROOT geral e o legado são
habitados exatamente juntos. -/
theorem final_rootU_iff_legado (H : HodgeModel.{0, 0}) (Y : YMModel.{0, 0, 0})
    (cp fa pr em : Prop) :
    Nonempty (FINAL_ROOT (SRealU H Y cp fa pr em)) ↔ Nonempty (FINAL_ROOT (SReal H Y cp fa pr em)) :=
  (final_rootU_nonempty_iff H Y cp fa pr em).trans
    (Iff.trans
      ⟨fun ⟨h1, h2, h3, h4, l⟩ => ⟨h1, h2, h3, h4, (lacunasU_iff H Y).mp l⟩,
       fun ⟨h1, h2, h3, h4, l⟩ => ⟨h1, h2, h3, h4, (lacunasU_iff H Y).mpr l⟩⟩
      (final_root_real_nonempty_iff H Y cp fa pr em).symm)

/-- `Completa` com universos livres. -/
def CompletaU (H : HodgeModel.{u, v}) (Y : YMModel.{a, b, c}) : Prop :=
  LacunasU H Y ↔ FolhasAbertasU H Y

theorem completaU (H : HodgeModel.{u, v}) (Y : YMModel.{a, b, c}) : CompletaU H Y :=
  ⟨folhasU_de_lacunasU, lacunasU_de_folhasU⟩

/-- FINAL_ROOT auditado com universos livres. -/
abbrev SRealAuditadoU (H : HodgeModel.{u, v}) (Y : YMModel.{a, b, c}) : VerificationSpec :=
  SRealU H Y (CompletaU H Y) (GateHodge H ∧ GateYM Y) True True

theorem auditadoU_nonempty_iff (H : HodgeModel.{u, v}) (Y : YMModel.{a, b, c}) :
    Nonempty (FINAL_ROOT (SRealAuditadoU H Y)) ↔ GateHodge H ∧ GateYM Y ∧ LacunasU H Y :=
  (final_rootU_nonempty_iff H Y (CompletaU H Y) (GateHodge H ∧ GateYM Y) True True).trans
    ⟨fun ⟨_, hf, _, _, hL⟩ => ⟨hf.1, hf.2, hL⟩,
     fun ⟨hH, hY, hL⟩ => ⟨completaU H Y, ⟨hH, hY⟩, trivial, trivial, hL⟩⟩

/-- Transporte do FINAL_ROOT auditado geral para o auditado legado (universo 0). -/
theorem auditadoU_iff_auditado (H : HodgeModel.{0, 0}) (Y : YMModel.{0, 0, 0}) :
    Nonempty (FINAL_ROOT (SRealAuditadoU H Y)) ↔ Nonempty (FINAL_ROOT (SRealAuditado H Y)) :=
  (auditadoU_nonempty_iff H Y).trans
    (Iff.trans
      ⟨fun ⟨g1, g2, l⟩ => ⟨g1, g2, (lacunasU_iff H Y).mp l⟩,
       fun ⟨g1, g2, l⟩ => ⟨g1, g2, (lacunasU_iff H Y).mpr l⟩⟩
      (auditado_nonempty_iff H Y).symm)

/-- **Os modelos concretos da Mathlib passam a ser admissíveis** no FINAL_ROOT auditado
(antes não tipavam). A fidelidade deles continua dependendo de `DadosHodge`/`DadosYM` (L3/L5). -/
noncomputable def concreto_admissivel (D : ATK.Oraculo.ModelosConcretos.DadosHodge)
    (E : ATK.Oraculo.ModelosConcretos.DadosYM) : VerificationSpec :=
  SRealAuditadoU (ATK.Oraculo.ModelosConcretos.modeloHodge D) (ATK.Oraculo.ModelosConcretos.modeloYM E)

theorem concreto_nonempty_iff (D : ATK.Oraculo.ModelosConcretos.DadosHodge)
    (E : ATK.Oraculo.ModelosConcretos.DadosYM) :
    Nonempty (FINAL_ROOT (concreto_admissivel D E)) ↔
      GateHodge (ATK.Oraculo.ModelosConcretos.modeloHodge D) ∧
      GateYM (ATK.Oraculo.ModelosConcretos.modeloYM E) ∧
      LacunasU (ATK.Oraculo.ModelosConcretos.modeloHodge D) (ATK.Oraculo.ModelosConcretos.modeloYM E) :=
  auditadoU_nonempty_iff (ATK.Oraculo.ModelosConcretos.modeloHodge D)
    (ATK.Oraculo.ModelosConcretos.modeloYM E)

end ATK.Oraculo.Universos

#print axioms ATK.Oraculo.Universos.lacunasU_iff
#print axioms ATK.Oraculo.Universos.final_rootU_iff_legado
#print axioms ATK.Oraculo.Universos.auditadoU_nonempty_iff
#print axioms ATK.Oraculo.Universos.auditadoU_iff_auditado
#print axioms ATK.Oraculo.Universos.concreto_nonempty_iff

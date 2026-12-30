import ATK.HerancaRH
import ATK.Oraculo.GateFidelidade20261230

/-!
# Folha `rh` por herança externa, propagada ao FINAL_ROOT auditado (30/12/2026)

Módulo da raiz opcional `ATKExterno` (importa `Main` de `lsernau/grh-lean`, prova de Alpöge/Claude,
20/11/2026). Respeita a decisão de 21/12/2026: **prova externa não fecha linha**. Aqui ela só recebe o
estatuto `herancaExterna` e é propagada, para medir o que sobra:

* `folha_rh`: `ATK.Termos.RH.produtor` é `ATK.HerancaRH.herdado_zeroFora_vazio` (mesmo tipo,
  `IsEmpty ATK.ForaDaLinha.ZeroFora`);
* `auditado_com_heranca_iff`: com a folha `rh` herdada, o FINAL_ROOT auditado equivale aos dois gates
  e às **10 folhas restantes**.

Nenhuma contagem oficial muda; isso é decisão do autor.
-/

namespace ATK.Oraculo.HerancaFolhas

open ATK.Conditional.Hodge ATK.Conditional.YangMills ATK.FinalRootSpec ATK.Oraculo.GateFidelidade

/-- A folha `rh`, herdada da prova externa. -/
theorem folha_rh : ATK.Termos.RH.produtor := ATK.HerancaRH.herdado_zeroFora_vazio

/-- Estatuto da folha `rh` nesta rota. -/
def estatuto_rh : Estatuto := .herancaExterna

theorem estatuto_rh_nao_fecha : estatuto_rh.fecha = false := rfl

/-- Com `rh` herdada: FINAL_ROOT auditado ⟺ gates ∧ as 10 folhas restantes. -/
theorem auditado_com_heranca_iff (H : HodgeModel.{0, 0}) (Y : YMModel.{0, 0, 0}) :
    Nonempty (FINAL_ROOT (SRealAuditado H Y)) ↔
      GateHodge H ∧ GateYM Y ∧
      (ATK.Termos.Beal.produtor ∧
        ATK.Termos.NS.produtorO3 ATK.LigacaoNS.modeloNS ∧
        ATK.Termos.PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT ∧
        ATK.Termos.BSD.ponteB6 ATK.BSDRefinada.modeloCompleto ∧
        ATK.Termos.BSD.produtorO6 ATK.BSDRefinada.modeloCompleto ∧
        ATK.Termos.BSD.produtorO7 ATK.BSDRefinada.modeloCompleto ∧
        ATK.Termos.Hodge.ponteB5 H ∧ ATK.Termos.Hodge.produtorO5 H ∧
        ATK.Termos.YM.ponteB7 Y ∧ ATK.Termos.YM.produtorO8 Y) :=
  (auditado_nonempty_iff H Y).trans
    ⟨fun ⟨g1, g2, l⟩ =>
       ⟨g1, g2, l.beal, l.nsO3, l.pnp, l.bsdB6, l.bsdO6, l.bsdO7, l.hodgeB5, l.hodgeO5, l.ymB7, l.ymO8⟩,
     fun ⟨g1, g2, b, n, p, b6, o6, o7, h5, ho5, y7, y8⟩ =>
       ⟨g1, g2, ATK.Oraculo.lacunas_de_folhas ⟨folha_rh, b, n, p, b6, o6, o7, h5, ho5, y7, y8⟩⟩⟩

end ATK.Oraculo.HerancaFolhas

#print axioms ATK.Oraculo.HerancaFolhas.folha_rh
#print axioms ATK.Oraculo.HerancaFolhas.auditado_com_heranca_iff

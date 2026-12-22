import ATK.XiCrescimento
import ATK.ObligationChains
import ATK.JanelasOrdemK

/-!
# Mapa de lacunas do FINAL_ROOT (22/12/2026): o lema de não-enfraquecimento e a descarga de RH.2

Arquivo do mapa `papers/mapa-lacunas/MAPA_LACUNAS_FINAL_ROOT.md`. Não é importado por `ATK.lean` nem
por `ATKExtra.lean`: entra no build só quando for compilado de propósito
(`lake env lean ATK/MapaLacunas.lean`). Estado: KERNEL_PENDING até essa compilação.

1. **Não existe elo estritamente mais fraco** (`sem_elo_estritamente_mais_fraco`): se o certificado
   `C` está provado e `C ∧ G → P`, então `G → P`; logo `G` nunca é estritamente mais fraco que `P`.
   Se além disso `P → G` (o elo é um resíduo de `P`), então `G ↔ P` (`elo_residual_equivalente`).
2. **RH.2 está fechado no kernel**: `ObligationChains.RH_Edrei` é exatamente o tipo de
   `XiCresc.tn_de_rh` (`rh_edrei`). Os teoremas de cadeia que recebiam `RH_Edrei` como hipótese
   ficam incondicionais: `RH ↔ TN`, refutação de RH por um menor negativo de Toeplitz dos `aₙ` de
   `Ξ`, por uma janela 3×3 negativa ou por uma janela `k×k` negativa, e `D_∞ = 0 ↔ TN`.
-/

namespace ATK.MapaLacunas

/-! ## 1. Lema lógico -/

/-- Com `C` provado, o elo `G` de `C ∧ G → P` já implica `P` sozinho. -/
theorem elo_implica {C G P : Prop} (hC : C) (h : C ∧ G → P) : G → P :=
  fun hG => h ⟨hC, hG⟩

/-- Um elo residual (`P → G`) de um certificado provado é equivalente ao problema. -/
theorem elo_residual_equivalente {C G P : Prop} (hC : C) (h : C ∧ G → P) (hw : P → G) : G ↔ P :=
  ⟨elo_implica hC h, hw⟩

/-- **Não existe elo estritamente mais fraco** que o problema relativo a um certificado provado. -/
theorem sem_elo_estritamente_mais_fraco {C G P : Prop} (hC : C) (h : C ∧ G → P) :
    ¬ ((P → G) ∧ ¬ (G → P)) :=
  fun hw => hw.2 (elo_implica hC h)

/-! ## 2. RH.2 descarregado -/

/-- **RH.2 (`RH_Edrei`) é teorema**: é `ATK.XiCresc.tn_de_rh`. -/
theorem rh_edrei : ATK.ObligationChains.RH_Edrei :=
  fun h => ATK.XiCresc.tn_de_rh h

/-- `RH ↔ TN` sem hipótese. -/
theorem rh_iff_tn : RiemannHypothesis ↔ ATK.ObligationChains.RH_TN :=
  ATK.ObligationChains.rh_iff_tn rh_edrei

/-- Refutação de RH por um menor negativo da Toeplitz dos `aₙ`, sem hipótese. -/
theorem nao_rh_de_menor {r : ℕ} {I J : Fin r → ℕ} (hI : StrictMono I) (hJ : StrictMono J)
    (hneg : ((ATK.ToeplitzTN.toep ATK.XiTP.aXi).submatrix I J).det < 0) :
    ¬ RiemannHypothesis :=
  ATK.ObligationChains.nao_rh_de_menor rh_edrei hI hJ hneg

/-- Refutação de RH por uma janela 3×3 negativa, sem hipótese. -/
theorem nao_rh_de_janela (n : ℕ) (h : (ATK.ObligationChains.janela n).det < 0) :
    ¬ RiemannHypothesis :=
  ATK.ObligationChains.nao_rh_de_janela rh_edrei n h

/-- Refutação de RH por uma janela `k×k` negativa, sem hipótese. -/
theorem nao_rh_de_janelaK (k n : ℕ) (h : (ATK.JanelasOrdemK.janelaK k n).det < 0) :
    ¬ RiemannHypothesis :=
  ATK.JanelasOrdemK.nao_rh_de_janelaK rh_edrei k n h

/-- RH ⇒ `cD₃ ≥ 0` em toda janela (RH.3 é consequência necessária de RH). -/
theorem rh_cd3_de_rh (h : RiemannHypothesis) : ATK.ObligationChains.RH_CD3 :=
  fun n => ATK.ObligationChains.tn_janela (rh_edrei h) n

/-- RH ⇒ janelas de toda ordem `≥ 0`. -/
theorem rh_cdk_de_rh (h : RiemannHypothesis) (k : ℕ) : ATK.JanelasOrdemK.RH_CDk k :=
  ATK.JanelasOrdemK.rh_cdk_de_tn (rh_edrei h) k

/-- `D_∞ = 0 ↔ TN` sem hipótese. -/
theorem dinf_iff_tn : ATK.ObligationChains.RH_DInf ↔ ATK.ObligationChains.RH_TN :=
  ATK.ObligationChains.dinf_iff_tn rh_edrei

end ATK.MapaLacunas

#print axioms ATK.MapaLacunas.sem_elo_estritamente_mais_fraco
#print axioms ATK.MapaLacunas.elo_residual_equivalente
#print axioms ATK.MapaLacunas.rh_edrei
#print axioms ATK.MapaLacunas.rh_iff_tn
#print axioms ATK.MapaLacunas.nao_rh_de_menor
#print axioms ATK.MapaLacunas.nao_rh_de_janela
#print axioms ATK.MapaLacunas.nao_rh_de_janelaK
#print axioms ATK.MapaLacunas.rh_cd3_de_rh
#print axioms ATK.MapaLacunas.rh_cdk_de_rh
#print axioms ATK.MapaLacunas.dinf_iff_tn

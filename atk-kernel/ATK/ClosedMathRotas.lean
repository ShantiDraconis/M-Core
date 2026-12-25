import ATK.ClosedMathReal
import ATK.MordellWeilGeral

/-!
# Um certificado por problema; `Lacunas` é uma rota suficiente, não a única

`ATK.ClosedMathReal.closedMath_real` prova o alvo a partir da estrutura `Lacunas` (14 campos). Este
módulo separa o alvo em **sete certificados independentes**, um por problema, cada um igual ao
enunciado original:

* `alvo_iff_certificados` — o alvo é exatamente a conjunção dos sete certificados;
* `alvo_de_certificados` — o FINAL_ROOT clássico é a composição dos sete, recebidos um a um;
* `rota_lacuna_*` — os campos de `Lacunas` de cada problema dão o certificado daquele problema,
  sem exigir os outros seis;
* `certificados_de_lacunas` — `Lacunas` implica os sete certificados (a rota antiga continua válida);
* `LacunasSemMW` e `alvo_de_lacunasSemMW` — com Mordell–Weil já provado no kernel
  (`ATK.MordellWeilGeral.mordellWeil`), a rota por lacunas pede 13 campos, não 14.

Qualquer termo do tipo `CertRH`, `CertBeal`, … aceito pelo kernel certifica aquele problema, venha
de `Lacunas` ou de uma prova direta. Nada aqui prova uma das conjecturas: o estado clássico continua
0/7, e nenhum axioma ou `sorry` é acrescentado.
-/

namespace ATK.ClosedMathRotas

open ATK.Termos ATK.ClosedMathReal

/-! ## Os sete certificados, um por problema -/

/-- Certificado de RH: o enunciado da Mathlib. -/
abbrev CertRH : Prop := RiemannHypothesis
/-- Certificado de Beal. -/
abbrev CertBeal : Prop := ATK.Conditional.Beal.BealConjecture
/-- Certificado de Navier–Stokes: o enunciado (A) do Clay sobre os objetos da Mathlib. -/
abbrev CertNS : Prop := NSReal
/-- Certificado de P vs NP: `P ≠ NP` sobre `Turing.FinTM2`. -/
abbrev CertPNP : Prop := ATK.LigacaoPNP.PneNP
/-- Certificado de BSD: posto e fórmula refinada. -/
abbrev CertBSD : Prop := ATK.BSDRefinada.ClayBSDCompleto
/-- Certificado de Hodge, sobre o modelo `H`. -/
abbrev CertHodge (H : ATK.Conditional.Hodge.HodgeModel.{0, 0}) : Prop :=
  ATK.Conditional.Hodge.HodgeConjecture H
/-- Certificado de Yang–Mills, sobre o modelo `Y`. -/
abbrev CertYM (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop :=
  ATK.Conditional.YangMills.ClayYM Y

/-- Os sete certificados, cada um um campo próprio. -/
structure Certificados (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop where
  rh : CertRH
  beal : CertBeal
  ns : CertNS
  pnp : CertPNP
  bsd : CertBSD
  hodge : CertHodge H
  ym : CertYM Y

variable {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}} {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}

/-- O alvo de `ClosedMathReal` é exatamente a conjunção dos sete certificados. -/
theorem alvo_iff_certificados : ClosedMathRealAlvo H Y ↔ Certificados H Y := by
  constructor
  · rintro ⟨⟨a, b, c, d, e⟩, f, g⟩
    exact ⟨a, b, c, d, e, f, g⟩
  · rintro ⟨a, b, c, d, e, f, g⟩
    exact ⟨⟨a, b, c, d, e⟩, f, g⟩

/-- O FINAL_ROOT clássico como composição dos sete certificados, recebidos um a um. -/
theorem alvo_de_certificados (rh : CertRH) (beal : CertBeal) (ns : CertNS) (pnp : CertPNP)
    (bsd : CertBSD) (hodge : CertHodge H) (ym : CertYM Y) : ClosedMathRealAlvo H Y :=
  alvo_iff_certificados.mpr ⟨rh, beal, ns, pnp, bsd, hodge, ym⟩

/-! ## A rota por lacunas, problema a problema -/

/-- RH pelos campos de `Lacunas` só de RH. -/
theorem rota_lacuna_rh (h : RH.produtor) : CertRH := RH.fecha h

/-- Beal pelos campos de `Lacunas` só de Beal. -/
theorem rota_lacuna_beal (h : Beal.produtor) : CertBeal := Beal.fecha h

/-- Navier–Stokes pelos campos B3 e O3. -/
theorem rota_lacuna_ns (hb : NS.ponteB3 ATK.LigacaoNS.modeloNS)
    (ho : NS.produtorO3 ATK.LigacaoNS.modeloNS) : CertNS :=
  ATK.LigacaoNS.clayA_iff.mp (NS.fecha hb ho)

/-- P vs NP pelo campo O4 (a ponte de Cook–Levin já está provada no kernel). -/
theorem rota_lacuna_pnp (h : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT) : CertPNP :=
  ATK.ModeloPNP.fiel.mp (PNP.fecha ATK.CookLevinNP.cookLevin h)

/-- BSD pelos campos de modularidade, Mordell–Weil, B6, O6 e O7. -/
theorem rota_lacuna_bsd (hMod : ATK.LigacaoBSD.Modularidade) (hMW : ATK.LigacaoBSD.MordellWeil)
    (h6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto) (o6 : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto)
    (o7 : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto) : CertBSD :=
  (ATK.BSDRefinada.bsdFull_iff hMod hMW).mp (BSD.fecha h6 o6 o7)

/-- BSD sem a hipótese de Mordell–Weil: ela já está provada em `ATK.MordellWeilGeral`. -/
theorem rota_lacuna_bsd_sem_mw (hMod : ATK.LigacaoBSD.Modularidade)
    (h6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto) (o6 : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto)
    (o7 : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto) : CertBSD :=
  rota_lacuna_bsd hMod ATK.MordellWeilGeral.mordellWeil h6 o6 o7

/-- Hodge pelos campos B5 e O5, sobre o modelo `H`. -/
theorem rota_lacuna_hodge (hb : Hodge.ponteB5 H) (ho : Hodge.produtorO5 H) : CertHodge H :=
  Hodge.fecha hb ho

/-- Yang–Mills pelos campos B7 e O8, sobre o modelo `Y`. -/
theorem rota_lacuna_ym (hb : YM.ponteB7 Y) (ho : YM.produtorO8 Y) : CertYM Y :=
  YM.fecha hb ho

/-- A rota antiga continua valendo: `Lacunas` dá os sete certificados. -/
theorem certificados_de_lacunas (L : Lacunas H Y) : Certificados H Y :=
  alvo_iff_certificados.mp (closedMath_real L)

/-! ## Lacunas sem o campo de Mordell–Weil -/

/-- As lacunas de `ClosedMathReal` sem `mordellWeil`, que o kernel já provou: 13 campos. -/
structure LacunasSemMW (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop where
  rh : RH.produtor
  beal : Beal.produtor
  nsB3 : NS.ponteB3 ATK.LigacaoNS.modeloNS
  nsO3 : NS.produtorO3 ATK.LigacaoNS.modeloNS
  pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  modularidade : ATK.LigacaoBSD.Modularidade
  bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdO6 : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdO7 : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  hodgeB5 : Hodge.ponteB5 H
  hodgeO5 : Hodge.produtorO5 H
  ymB7 : YM.ponteB7 Y
  ymO8 : YM.produtorO8 Y

/-- As 13 lacunas restantes bastam para as 14 de `ClosedMathReal`. -/
theorem lacunas_de_semMW (L : LacunasSemMW H Y) : Lacunas H Y :=
  ⟨L.rh, L.beal, L.nsB3, L.nsO3, L.pnp, L.modularidade, ATK.MordellWeilGeral.mordellWeil,
    L.bsdB6, L.bsdO6, L.bsdO7, L.hodgeB5, L.hodgeO5, L.ymB7, L.ymO8⟩

/-- O alvo a partir das 13 lacunas. -/
theorem alvo_de_lacunasSemMW (L : LacunasSemMW H Y) : ClosedMathRealAlvo H Y :=
  closedMath_real (lacunas_de_semMW L)

end ATK.ClosedMathRotas

#print axioms ATK.ClosedMathRotas.alvo_iff_certificados
#print axioms ATK.ClosedMathRotas.alvo_de_certificados
#print axioms ATK.ClosedMathRotas.rota_lacuna_rh
#print axioms ATK.ClosedMathRotas.rota_lacuna_beal
#print axioms ATK.ClosedMathRotas.rota_lacuna_ns
#print axioms ATK.ClosedMathRotas.rota_lacuna_pnp
#print axioms ATK.ClosedMathRotas.rota_lacuna_bsd
#print axioms ATK.ClosedMathRotas.rota_lacuna_bsd_sem_mw
#print axioms ATK.ClosedMathRotas.rota_lacuna_hodge
#print axioms ATK.ClosedMathRotas.rota_lacuna_ym
#print axioms ATK.ClosedMathRotas.certificados_de_lacunas
#print axioms ATK.ClosedMathRotas.lacunas_de_semMW
#print axioms ATK.ClosedMathRotas.alvo_de_lacunasSemMW

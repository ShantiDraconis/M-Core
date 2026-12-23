import ATK.FinalRootSpec
import ATK.ConcreteProofGraph

/-!
# FINAL_ROOT — fonte formal única do pacote `atk-kernel/FINAL_ROOT/`

Este módulo é a **autoridade demonstrativa** do pacote. Os outros formatos (`.json`, `.tex`, `.pdf`,
`.py`, `.smt2`, `.toml`, `.yaml`, `.dot`, `.md`) são gerados a partir dele e dos módulos que ele
importa, por `FINAL_ROOT.py`. Nenhum formato auxiliar substitui um termo deste arquivo.

Ele não cria uma segunda matemática: reexporta, com nomes estáveis, a cadeia que já está no kernel
e acrescenta só composições dessa cadeia.

* **Definição terminal** — `FinalRootReal H Y c f pr e`: o tipo `ATK.FinalRootSpec.FINAL_ROOT`
  sobre a especificação fiel `ATK.FinalRootSpec.SReal` (uma obrigação: as 14 lacunas reais
  `ATK.ClosedMathReal.Lacunas H Y`; Hodge e Yang–Mills sobre os modelos `H`, `Y`).
* **Exatidão** — `nonempty_iff_campos`: o tipo é habitado exatamente quando os quatro metadados
  valem e os 14 campos de `ATK.ConcreteProofGraph.Endpoint` valem.
* **Habitantes de campo** — `campo_nsB3`, `campo_mordellWeil`: os dois campos que já têm termo no
  kernel (`ATK.NSCriterio.criterio`, `ATK.MordellWeilGeral.mordellWeil`).
* **Resíduo exato** — `nonempty_iff_residuo`: com esses dois termos, o tipo é habitado exatamente
  quando os metadados valem e os 12 campos restantes valem.
* **Fechamento condicional** — `alvo_de_residuo`: os 12 campos restantes dão o alvo
  `ATK.ClosedMathReal.ClosedMathRealAlvo H Y`.
* **Refutação** — `vazio_se_refutado`: refutar um dos cinco enunciados reais esvazia o tipo.

**Habitante terminal.** Não existe aqui, nem em nenhum módulo importado, um termo de
`FinalRootReal H Y c f pr e`. Os 12 campos restantes incluem RH, Beal, P ≠ NP e o núcleo de NS,
BSD, Hodge e YM; para RH, Beal e P vs NP o kernel já mostra que o campo é **equivalente** ao
enunciado real (`ATK.ClosedMathReal.tres_lacunas_iff`). Este arquivo não usa `sorry`, `admit`,
`axiom` nem `native_decide`.

Compilação: `lake build FINAL_ROOT` (alvo próprio no `lakefile.toml`, fora do alvo padrão).
-/

namespace FINAL_ROOT

/-! ## 1. Definição terminal -/

/-- Especificação de verificação (espelho de `MCore.GlobalVerification.VerificationSpec`). -/
abbrev Spec := ATK.FinalRootSpec.VerificationSpec

/-- O `FINAL_ROOT` sobre uma especificação qualquer (espelho da V2). -/
abbrev Root (S : ATK.FinalRootSpec.VerificationSpec) := ATK.FinalRootSpec.FINAL_ROOT S

/-- A especificação fiel: uma obrigação, as 14 lacunas reais. -/
abbrev SpecReal (H : ATK.ConcreteProofGraph.HModel) (Y : ATK.ConcreteProofGraph.YModel)
    (c f pr e : Prop) := ATK.FinalRootSpec.SReal H Y c f pr e

/-- **Definição terminal**: o tipo cujo habitante é o `FINAL_ROOT` real. -/
abbrev FinalRootReal (H : ATK.ConcreteProofGraph.HModel) (Y : ATK.ConcreteProofGraph.YModel)
    (c f pr e : Prop) := ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)

/-- Os 14 campos (endpoints) das lacunas reais. -/
abbrev Campo := ATK.ConcreteProofGraph.Endpoint

/-- O enunciado exato de cada campo. -/
abbrev enunciado := ATK.ConcreteProofGraph.statement

/-! ## 2. Cadeia demonstrativa já certificada (reexportação) -/

alias exato_real := ATK.FinalRootSpec.final_root_real_nonempty_iff
alias lacunas_de_real := ATK.FinalRootSpec.lacunas_de_final_root_real
alias alvo_de_real := ATK.FinalRootSpec.alvo_de_final_root_real
alias exato_clay := ATK.FinalRootSpec.final_root_nonempty_iff
alias produtores_de_clay := ATK.FinalRootSpec.produtores_de_final_root
alias campos_iff_lacunas := ATK.ConcreteProofGraph.exact_fields_iff
alias fechamento_condicional := ATK.ClosedMathReal.closedMath_real
alias campos_iniciais := ATK.ConcreteProofGraph.verified_initial
alias modularidade_de_O7 := ATK.ConcreteProofGraph.modularity_from_o7
alias nucleo_rigido_nao_vazio := ATK.ConcreteProofGraph.not_empty_at_initial
alias compor_de_cobertura := ATK.ConcreteProofGraph.compose_from_verified_coverage
alias raiz_de_produtores := ATK.FinalRoot.raiz_de_produtores
alias produtores_fieis_de_raiz := ATK.FinalRoot.produtores_fieis_de_raiz
alias tres_lacunas_iff := ATK.ClosedMathReal.tres_lacunas_iff

/-! ## 2b. Teoremas incondicionais do kernel que a cadeia usa (pontes e ligações verificadas)

Todos estão no fecho de imports deste arquivo e no registro com estado `VERIFIED`
(`registro/GLOBAL_STATE.json`, `obrigacoes`). São matemática publicada formalizada; nenhum deles
é um dos 12 campos restantes. -/

/-- B1 (Nyman 1950, Beurling 1955, Báez-Duarte 2003): critério de Báez-Duarte. -/
alias ponte_B1 := ATK.BaezDuarteBridge.baezDuarteCriterion
/-- B3 (Leray 1934): critério de explosão da enstrofia no modelo genuíno de NS. -/
alias ponte_B3 := ATK.NSCriterio.criterio
/-- B4 (Cook 1971, Levin 1973): Cook–Levin sobre `Turing.FinTM2` em tempo polinomial. -/
alias ponte_B4 := ATK.CookLevinNP.cookLevin
/-- L1: o enunciado Clay (A) de NS equivale ao paramétrico no modelo genuíno. -/
alias ligacao_L1 := ATK.LigacaoNS.clayA_iff
/-- L2: fidelidade do modelo de P vs NP. -/
alias ligacao_L2 := ATK.ModeloPNP.fielL2
/-- L2: `PneNP modeloPNP ↔ classeP ≠ classeNP`. -/
alias ligacao_L2_fiel := ATK.ModeloPNP.fiel
/-- Mordell–Weil: `E(ℚ)` é finitamente gerado para toda curva elíptica `E/ℚ`. -/
alias mordellWeil_fg := ATK.MordellWeilGeral.mordellWeil_fg

/-! ## 3. Exatidão sobre os 14 campos -/

/-- **Exatidão**: o `FINAL_ROOT` real é habitado exatamente quando os metadados valem e os 14
campos valem. -/
theorem nonempty_iff_campos (H : ATK.ConcreteProofGraph.HModel)
    (Y : ATK.ConcreteProofGraph.YModel) (c f pr e : Prop) :
    Nonempty (FinalRootReal H Y c f pr e) ↔
      c ∧ f ∧ pr ∧ e ∧
        ∀ i : ATK.ConcreteProofGraph.Endpoint, ATK.ConcreteProofGraph.statement H Y i :=
  (ATK.FinalRootSpec.final_root_real_nonempty_iff H Y c f pr e).trans
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (ATK.ConcreteProofGraph.exact_fields_iff H Y).symm))))

/-! ## 4. Habitantes de campo (2 de 14) -/

/-- Campo `nsB3` (ponte B3, critério de explosão da enstrofia no modelo genuíno). -/
theorem campo_nsB3 (H : ATK.ConcreteProofGraph.HModel) (Y : ATK.ConcreteProofGraph.YModel) :
    ATK.ConcreteProofGraph.statement H Y .nsB3 :=
  ATK.NSCriterio.criterio

/-- Campo `mordellWeil` (o posto de `E(ℚ)` é finito para toda curva elíptica sobre `ℚ`). -/
theorem campo_mordellWeil (H : ATK.ConcreteProofGraph.HModel)
    (Y : ATK.ConcreteProofGraph.YModel) :
    ATK.ConcreteProofGraph.statement H Y .mordellWeil :=
  ATK.MordellWeilGeral.mordellWeil

/-! ## 5. Resíduo exato (12 de 14) -/

/-- Os 12 campos fora de `ATK.ConcreteProofGraph.initial` bastam para os 14. -/
theorem campos_de_residuo (H : ATK.ConcreteProofGraph.HModel)
    (Y : ATK.ConcreteProofGraph.YModel)
    (hres : ∀ i : ATK.ConcreteProofGraph.Endpoint, i ∉ ATK.ConcreteProofGraph.initial →
      ATK.ConcreteProofGraph.statement H Y i) :
    ∀ i : ATK.ConcreteProofGraph.Endpoint, ATK.ConcreteProofGraph.statement H Y i := by
  intro i
  rcases Classical.em (i ∈ ATK.ConcreteProofGraph.initial) with hi | hi
  · exact ATK.ConcreteProofGraph.verified_initial H Y i hi
  · exact hres i hi

/-- **Resíduo exato**: o `FINAL_ROOT` real é habitado exatamente quando os metadados valem e os
12 campos restantes valem. -/
theorem nonempty_iff_residuo (H : ATK.ConcreteProofGraph.HModel)
    (Y : ATK.ConcreteProofGraph.YModel) (c f pr e : Prop) :
    Nonempty (FinalRootReal H Y c f pr e) ↔
      c ∧ f ∧ pr ∧ e ∧
        ∀ i : ATK.ConcreteProofGraph.Endpoint, i ∉ ATK.ConcreteProofGraph.initial →
          ATK.ConcreteProofGraph.statement H Y i := by
  refine (nonempty_iff_campos H Y c f pr e).trans ⟨?_, ?_⟩
  · rintro ⟨hc, hf, hpr, he, h⟩
    exact ⟨hc, hf, hpr, he, fun i _ => h i⟩
  · rintro ⟨hc, hf, hpr, he, h⟩
    exact ⟨hc, hf, hpr, he, campos_de_residuo H Y h⟩

/-- **Fechamento condicional ao resíduo**: os 12 campos restantes dão o alvo real. -/
theorem alvo_de_residuo (H : ATK.ConcreteProofGraph.HModel) (Y : ATK.ConcreteProofGraph.YModel)
    (hres : ∀ i : ATK.ConcreteProofGraph.Endpoint, i ∉ ATK.ConcreteProofGraph.initial →
      ATK.ConcreteProofGraph.statement H Y i) :
    ATK.ClosedMathReal.ClosedMathRealAlvo H Y :=
  ATK.ClosedMathReal.closedMath_real
    ((ATK.ConcreteProofGraph.exact_fields_iff H Y).mp (campos_de_residuo H Y hres))

/-! ## 6. Refutação -/

/-- **Refutação**: se os cinco enunciados reais não valem, o `FINAL_ROOT` real é vazio. -/
theorem vazio_se_refutado (H : ATK.ConcreteProofGraph.HModel)
    (Y : ATK.ConcreteProofGraph.YModel) (c f pr e : Prop)
    (h : ¬ ATK.ClosedMathReal.EnunciadosReais) :
    IsEmpty (FinalRootReal H Y c f pr e) :=
  ⟨fun r => h (ATK.ClosedMathReal.enunciadosReais_de_lacunas
    (ATK.FinalRootSpec.lacunas_de_final_root_real (H := H) (Y := Y) (c := c) (f := f)
      (pr := pr) (e := e) r))⟩

end FINAL_ROOT

/-! ## 7. Auditoria transitiva de axiomas (saída esperada: só `propext`, `Classical.choice`,
`Quot.sound`) -/

#print axioms FINAL_ROOT.nonempty_iff_campos
#print axioms FINAL_ROOT.campo_nsB3
#print axioms FINAL_ROOT.campo_mordellWeil
#print axioms FINAL_ROOT.campos_de_residuo
#print axioms FINAL_ROOT.nonempty_iff_residuo
#print axioms FINAL_ROOT.alvo_de_residuo
#print axioms FINAL_ROOT.vazio_se_refutado
#print axioms FINAL_ROOT.exato_real
#print axioms FINAL_ROOT.alvo_de_real
#print axioms FINAL_ROOT.campos_iff_lacunas
#print axioms FINAL_ROOT.fechamento_condicional
#print axioms FINAL_ROOT.campos_iniciais
#print axioms FINAL_ROOT.modularidade_de_O7
#print axioms FINAL_ROOT.nucleo_rigido_nao_vazio
#print axioms FINAL_ROOT.raiz_de_produtores
#print axioms FINAL_ROOT.tres_lacunas_iff
#print axioms FINAL_ROOT.ponte_B1
#print axioms FINAL_ROOT.ponte_B3
#print axioms FINAL_ROOT.ponte_B4
#print axioms FINAL_ROOT.ligacao_L1
#print axioms FINAL_ROOT.ligacao_L2
#print axioms FINAL_ROOT.ligacao_L2_fiel
#print axioms FINAL_ROOT.mordellWeil_fg

import ATK.Oraculo.Fidelidade20261230

/-!
# Gate de fidelidade e estatutos (30/12/2026)

Correção estrutural das brechas de `ATK.Oraculo.Fidelidade20261230`, sem apagar nada:

* `Estatuto` separa formalmente o que um termo certifica: abstrato, condicional, instância, modelo
  fiel, herança externa, universal, terminal. Uma instância nunca conta como universal; um resultado
  abstrato (válido em todo modelo da interface) nunca conta como fechamento do problema clássico.
* `GateHodge H` e `GateYM Y`: condições **necessárias** que o modelo fiel cumpre (teoremas clássicos
  ou definições) e que excluem domínio vazio, predicados constantes e modelos triviais. **Não são
  suficientes**: fidelidade plena continua sendo L3/L5.
* O gate **não embute a conclusão**: há modelos que passam no gate com a conjectura verdadeira e
  outros com ela falsa (`gate_hodge_nao_decide`, `gate_ym_nao_decide`).
* `SRealAuditado H Y`: `faithful` deixa de ser proposição livre e passa a ser o gate; `complete`
  passa a ser `Completa H Y` (a redução às 11 folhas é exata, provado em `completa`).
  `provenance` e `empiricalValidation` falam de artefatos fora do kernel e são verificados por
  `atk-kernel/mcnf/verificar_metadados_20261230.py`.
* `auditado_rejeita_triviais`: o FINAL_ROOT auditado é vazio nos modelos triviais.

Os modelos abstratos e os resultados condicionais existentes ficam intactos; `SReal` não muda.
-/

namespace ATK.Oraculo.GateFidelidade

open ATK.Conditional.Hodge ATK.Conditional.YangMills ATK.FinalRootSpec ATK.Oraculo.Fidelidade

universe u v a b c

/-! ## Estatutos -/

/-- O que um termo de fato certifica. -/
inductive Estatuto where
  /-- vale em todo modelo da interface; não fala do objeto clássico -/
  | abstrato
  /-- vale sob hipóteses nomeadas ainda não provadas -/
  | condicional
  /-- vale para um objeto concreto (uma curva, uma caixa finita, uma faixa de altura) -/
  | instancia
  /-- vale num modelo que passa no gate, mas sem a ponte de fidelidade plena (L3/L5) -/
  | modeloFiel
  /-- termo de outro repositório, aceito pelo kernel, não produzido no ecossistema -/
  | herancaExterna
  /-- enunciado clássico completo, provado no kernel com os axiomas padrão -/
  | universal
  /-- FINAL_ROOT auditado habitado -/
  | terminal
  deriving DecidableEq, Repr

/-- Só `universal` e `terminal` fecham um problema; `herancaExterna` fecha por atribuição. -/
def Estatuto.fecha : Estatuto → Bool
  | .universal => true
  | .terminal => true
  | _ => false

theorem instancia_nao_fecha : Estatuto.fecha .instancia = false := rfl
theorem abstrato_nao_fecha : Estatuto.fecha .abstrato = false := rfl
theorem condicional_nao_fecha : Estatuto.fecha .condicional = false := rfl

/-! ## Gate de Hodge -/

/-- Condições necessárias do modelo fiel de Hodge (todas são teoremas clássicos sobre
`H^{2p}(X, ℚ)`): domínio não vazio; classes algébricas são de tipo (p,p); existe classe racional que
não é de Hodge (por exemplo em `H²` de uma K3 de posto de Picard < 22); existe classe algébrica (a do
hiperplano). -/
structure GateHodge (H : HodgeModel.{u, v}) : Prop where
  existeVariedade : ∃ X, H.SmoothProjective X
  algebricaHodge : ∀ (X : H.Variety) (p : ℕ) (α : H.Class X p), H.IsAlgebraic α → H.IsHodge α
  existeNaoHodge : ∃ X, H.SmoothProjective X ∧ ∃ (p : ℕ) (α : H.Class X p), ¬ H.IsHodge α
  existeAlgebrica : ∃ X, H.SmoothProjective X ∧ ∃ (p : ℕ) (α : H.Class X p), H.IsAlgebraic α

theorem nao_gate_hodgeTudo : ¬ GateHodge hodgeTudo := fun g => by
  obtain ⟨_, _, _, _, h⟩ := g.existeNaoHodge
  exact h True.intro

theorem nao_gate_hodgeNada : ¬ GateHodge hodgeNada := fun g => by
  obtain ⟨_, _, _, _, h⟩ := g.existeAlgebrica
  exact h

theorem nao_gate_vacuousHodge : ¬ GateHodge ATK.ModelFidelity.vacuousHodge := fun g => by
  obtain ⟨_, h⟩ := g.existeVariedade
  exact h

/-- Passa no gate e satisfaz a conjectura. -/
def hodgeGateSim : HodgeModel.{0, 0} where
  Variety := Unit
  SmoothProjective := fun _ => True
  dim := fun _ => 4
  Class := fun _ _ => Bool
  IsHodge := fun α => α = true
  IsAlgebraic := fun α => α = true

/-- Passa no gate e viola a conjectura (já em `p = 0`, logo também `KnownCases`). -/
def hodgeGateNao : HodgeModel.{0, 0} where
  Variety := Unit
  SmoothProjective := fun _ => True
  dim := fun _ => 4
  Class := fun _ _ => Fin 3
  IsHodge := fun α => α ≠ 2
  IsAlgebraic := fun α => α = 0

theorem gate_hodgeGateSim : GateHodge hodgeGateSim :=
  { existeVariedade := ⟨(), True.intro⟩
    algebricaHodge := fun _ _ _ h => h
    existeNaoHodge := ⟨(), True.intro, 0, false, show ¬ (false = true) from Bool.false_ne_true⟩
    existeAlgebrica := ⟨(), True.intro, 0, true, show true = true from rfl⟩ }

theorem gate_hodgeGateNao : GateHodge hodgeGateNao :=
  { existeVariedade := ⟨(), True.intro⟩
    algebricaHodge := fun _ _ (α : Fin 3) h => by
      have h' : α = 0 := h
      subst h'
      show (0 : Fin 3) ≠ 2
      decide
    existeNaoHodge := ⟨(), True.intro, 0, (2 : Fin 3), show ¬ ((2 : Fin 3) ≠ 2) from fun h => h rfl⟩
    existeAlgebrica := ⟨(), True.intro, 0, (0 : Fin 3), show (0 : Fin 3) = 0 from rfl⟩ }

/-- **O gate de Hodge não decide a conjectura.** -/
theorem gate_hodge_nao_decide :
    (GateHodge hodgeGateSim ∧ HodgeConjecture hodgeGateSim) ∧
    (GateHodge hodgeGateNao ∧ ¬ HodgeConjecture hodgeGateNao ∧
      ¬ ATK.Termos.Hodge.ponteB5 hodgeGateNao) :=
  ⟨⟨gate_hodgeGateSim, fun _ _ _ _ h => h⟩,
   ⟨gate_hodgeGateNao,
    fun h => absurd (h () True.intro 0 (1 : Fin 3) (show (1 : Fin 3) ≠ 2 by decide))
      (show ¬ ((1 : Fin 3) = 0) by decide),
    fun h => absurd (h () True.intro 0 (1 : Fin 3) (Or.inl (Nat.zero_le 1))
        (show (1 : Fin 3) ≠ 2 by decide))
      (show ¬ ((1 : Fin 3) = 0) by decide)⟩⟩

/-! ## Gate de Yang–Mills -/

/-- Condições necessárias do modelo fiel de YM: existe grupo compacto simples (SU(2)); "gap ≥ Δ" e
"decai à taxa m" são monótonos (definição de espectro ⊆ {0} ∪ [Δ, ∞) e de cota exponencial); uma
teoria quântica de YM não trivial não tem gap infinito; uma medida OS de YM não decai mais rápido que
toda exponencial. -/
structure GateYM (Y : YMModel.{a, b, c}) : Prop where
  existeGrupo : ∃ G, Y.CompactSimple G
  gapMonotono : ∀ (T : Y.Quantum) (Δ Δ' : ℝ), Y.GapAtLeast T Δ → Δ' ≤ Δ → Y.GapAtLeast T Δ'
  gapFinito : ∀ (G : Y.Group) (T : Y.Quantum), Y.IsQuantumYM G T → ∃ Δ : ℝ, ¬ Y.GapAtLeast T Δ
  clusterMonotono : ∀ (μ : Y.Euclidean) (m m' : ℝ), Y.ClusterRate μ m → m' ≤ m → Y.ClusterRate μ m'
  clusterFinito : ∀ (G : Y.Group) (μ : Y.Euclidean), Y.OSAxioms G μ → ∃ m : ℝ, ¬ Y.ClusterRate μ m

theorem nao_gate_ymTudo : ¬ GateYM ymTudo := fun g => by
  obtain ⟨_, h⟩ := g.gapFinito () () True.intro
  exact h True.intro

theorem nao_gate_vacuousYM : ¬ GateYM ATK.ModelFidelity.vacuousYM := fun g => by
  obtain ⟨_, h⟩ := g.existeGrupo
  exact h

/-- Passa no gate, com gap exatamente 1: satisfaz o alvo do Clay. -/
def ymGateSim : YMModel.{0, 0, 0} where
  Group := Unit
  CompactSimple := fun _ => True
  Euclidean := Unit
  OSAxioms := fun _ _ => True
  ClusterRate := fun _ m => m ≤ 1
  Quantum := Unit
  reconstruct := fun _ => ()
  IsQuantumYM := fun _ _ => True
  GapAtLeast := fun _ Δ => Δ ≤ 1

/-- Passa no gate, sem gap positivo: viola o alvo do Clay. -/
def ymGateNao : YMModel.{0, 0, 0} where
  Group := Unit
  CompactSimple := fun _ => True
  Euclidean := Unit
  OSAxioms := fun _ _ => True
  ClusterRate := fun _ m => m ≤ 0
  Quantum := Unit
  reconstruct := fun _ => ()
  IsQuantumYM := fun _ _ => True
  GapAtLeast := fun _ Δ => Δ ≤ 0

theorem gate_ymGateSim : GateYM ymGateSim :=
  { existeGrupo := ⟨(), True.intro⟩
    gapMonotono := fun _ _ _ h h' => le_trans h' h
    gapFinito := fun _ _ _ => ⟨2, show ¬ ((2 : ℝ) ≤ 1) by norm_num⟩
    clusterMonotono := fun _ _ _ h h' => le_trans h' h
    clusterFinito := fun _ _ _ => ⟨2, show ¬ ((2 : ℝ) ≤ 1) by norm_num⟩ }

theorem gate_ymGateNao : GateYM ymGateNao :=
  { existeGrupo := ⟨(), True.intro⟩
    gapMonotono := fun _ _ _ h h' => le_trans h' h
    gapFinito := fun _ _ _ => ⟨1, show ¬ ((1 : ℝ) ≤ 0) by norm_num⟩
    clusterMonotono := fun _ _ _ h h' => le_trans h' h
    clusterFinito := fun _ _ _ => ⟨1, show ¬ ((1 : ℝ) ≤ 0) by norm_num⟩ }

/-- **O gate de YM não decide o problema.** -/
theorem gate_ym_nao_decide :
    (GateYM ymGateSim ∧ ClayYM ymGateSim) ∧ (GateYM ymGateNao ∧ ¬ ClayYM ymGateNao) :=
  ⟨⟨gate_ymGateSim, fun _ _ => ⟨(), True.intro, 1, zero_lt_one, show (1 : ℝ) ≤ 1 from le_refl 1⟩⟩,
   ⟨gate_ymGateNao, fun h => by
      obtain ⟨_, _, Δ, hΔ, hg⟩ := h () True.intro
      exact (not_le.mpr hΔ) hg⟩⟩

/-! ## FINAL_ROOT auditado -/

/-- Metadado `complete` com conteúdo: a redução das 14 lacunas às 11 folhas é exata. -/
def Completa (H : HodgeModel.{0, 0}) (Y : YMModel.{0, 0, 0}) : Prop :=
  ATK.ClosedMathReal.Lacunas H Y ↔ ATK.Oraculo.FolhasAbertas H Y

/-- `Completa` é teorema, não parâmetro. -/
theorem completa (H : HodgeModel.{0, 0}) (Y : YMModel.{0, 0, 0}) : Completa H Y :=
  ⟨ATK.Oraculo.folhas_de_lacunas, ATK.Oraculo.lacunas_de_folhas⟩

/-- FINAL_ROOT auditado: `complete` é `Completa` (provado), `faithful` é o gate. `provenance` e
`empiricalValidation` falam de artefatos fora do kernel (commits, hashes, cálculos numéricos): ficam
`True` aqui e são verificados por `atk-kernel/mcnf/verificar_metadados_20261230.py`. -/
abbrev SRealAuditado (H : HodgeModel.{0, 0}) (Y : YMModel.{0, 0, 0}) : VerificationSpec :=
  SReal H Y (Completa H Y) (GateHodge H ∧ GateYM Y) True True

theorem auditado_nonempty_iff (H : HodgeModel.{0, 0}) (Y : YMModel.{0, 0, 0}) :
    Nonempty (FINAL_ROOT (SRealAuditado H Y)) ↔
      GateHodge H ∧ GateYM Y ∧ ATK.ClosedMathReal.Lacunas H Y :=
  (final_root_real_nonempty_iff H Y (Completa H Y) (GateHodge H ∧ GateYM Y) True True).trans
    ⟨fun ⟨_, hf, _, _, hL⟩ => ⟨hf.1, hf.2, hL⟩,
     fun ⟨hH, hY, hL⟩ => ⟨completa H Y, ⟨hH, hY⟩, trivial, trivial, hL⟩⟩

/-- **O FINAL_ROOT auditado rejeita os modelos triviais e vácuos**, qualquer que seja `Y` (ou `H`). -/
theorem auditado_rejeita_triviais (Y : YMModel.{0, 0, 0}) (H : HodgeModel.{0, 0}) :
    ¬ Nonempty (FINAL_ROOT (SRealAuditado hodgeTudo Y)) ∧
    ¬ Nonempty (FINAL_ROOT (SRealAuditado ATK.ModelFidelity.vacuousHodge Y)) ∧
    ¬ Nonempty (FINAL_ROOT (SRealAuditado H ymTudo)) ∧
    ¬ Nonempty (FINAL_ROOT (SRealAuditado H ATK.ModelFidelity.vacuousYM)) :=
  ⟨fun h => nao_gate_hodgeTudo ((auditado_nonempty_iff _ _).mp h).1,
   fun h => nao_gate_vacuousHodge ((auditado_nonempty_iff _ _).mp h).1,
   fun h => nao_gate_ymTudo ((auditado_nonempty_iff _ _).mp h).2.1,
   fun h => nao_gate_vacuousYM ((auditado_nonempty_iff _ _).mp h).2.1⟩

/-- Todo habitante do FINAL_ROOT auditado é habitante do FINAL_ROOT original com os mesmos
modelos: a auditoria só restringe, não acrescenta. -/
theorem auditado_implica_original {H : HodgeModel.{0, 0}} {Y : YMModel.{0, 0, 0}}
    (r : FINAL_ROOT (SRealAuditado H Y)) :
    Nonempty (FINAL_ROOT (SReal H Y True True True True)) :=
  (ATK.Oraculo.Fidelidade.metadados_verdadeiros H Y).mpr
    ((auditado_nonempty_iff H Y).mp ⟨r⟩).2.2

end ATK.Oraculo.GateFidelidade

#print axioms ATK.Oraculo.GateFidelidade.instancia_nao_fecha
#print axioms ATK.Oraculo.GateFidelidade.gate_hodge_nao_decide
#print axioms ATK.Oraculo.GateFidelidade.gate_ym_nao_decide
#print axioms ATK.Oraculo.GateFidelidade.auditado_nonempty_iff
#print axioms ATK.Oraculo.GateFidelidade.auditado_rejeita_triviais
#print axioms ATK.Oraculo.GateFidelidade.auditado_implica_original

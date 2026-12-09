/-!
# MCNF — registro auditável do estado das 7 linhas terminais

Só biblioteca padrão do Lean (sem Mathlib), sem `sorry`, sem `axiom`.
NÃO compilado na sessão que o gerou (sem toolchain): rode `lake env lean mcnf/MCNF.lean`.

Este arquivo REGISTRA o estado declarado em `scripts/terminal_gates.json` e em
`audits/status_calculado.md`. Não é auditoria nem prova de nenhum problema: os campos são
digitados. A fonte da verdade continua sendo o auditor (`scripts/universal_green.py`).

Regra de verde (de `terminal_gates.json`): o produtor está provado e, nas linhas paramétricas
(`faithful = false`), a ligação L* está `CLOSED`.
-/

namespace MCNF

inductive LineStatus where
  | green
  | unresolved
  deriving DecidableEq, Repr

structure TerminalLine where
  name : String
  /-- `faithful` do JSON: `true` = sem ligação paramétrica pendente. -/
  faithful : Bool
  /-- Ligação L* provada no kernel (irrelevante quando `faithful = true`). -/
  ligationProved : Bool
  /-- O portão de prova (teorema sem hipóteses) compila e passa o auditor. -/
  producerProved : Bool
  deriving DecidableEq, Repr

/-- Verde ⇔ produtor provado e (linha fiel ou ligação provada). Calculado, não digitado. -/
def TerminalLine.status (l : TerminalLine) : LineStatus :=
  if l.producerProved && (l.faithful || l.ligationProved) then .green else .unresolved

def nsLine    : TerminalLine := ⟨"NS",    false, true,  false⟩
def pnpLine   : TerminalLine := ⟨"PvsNP", false, true,  false⟩
def hodgeLine : TerminalLine := ⟨"Hodge", false, false, false⟩
def bsdLine   : TerminalLine := ⟨"BSD",   false, false, false⟩
def ymLine    : TerminalLine := ⟨"YM",    false, false, false⟩
def rhLine    : TerminalLine := ⟨"RH",    true,  true,  false⟩
def bealLine  : TerminalLine := ⟨"Beal",  true,  true,  false⟩

def lines : List TerminalLine :=
  [nsLine, pnpLine, hodgeLine, bsdLine, ymLine, rhLine, bealLine]

def allGreen (ls : List TerminalLine) : Bool :=
  ls.all fun l => l.status == LineStatus.green

def finalRootStatus : LineStatus :=
  if allGreen lines then .green else .unresolved

/-- Cada linha está `unresolved` porque `producerProved = false`. -/
theorem each_unresolved : lines.all (fun l => l.status == LineStatus.unresolved) = true := by
  decide

/-- Com o estado registrado hoje, a raiz final é `unresolved` (FINAL_ROOT = null). -/
theorem finalRoot_unresolved : finalRootStatus = LineStatus.unresolved := by
  decide

/-- Nenhuma linha vira verde sem produtor provado: não há atalho por ligação ou fidelidade. -/
theorem green_requires_producer (l : TerminalLine) (h : l.status = LineStatus.green) :
    l.producerProved = true := by
  unfold TerminalLine.status at h
  by_cases hp : l.producerProved = true
  · exact hp
  · simp [hp] at h

end MCNF

namespace MCNF

/-- Evidence-bearing gate: unlike Boolean records, this requires actual inhabitants. -/
structure CertifiedLine (Target Fidelity : Prop) where
  producer : Target
  faithful : Fidelity

theorem certifiedLine_iff (Target Fidelity : Prop) :
    Nonempty (CertifiedLine Target Fidelity) ↔ Target ∧ Fidelity := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.producer, h.faithful⟩
  · rintro ⟨hT, hF⟩
    exact ⟨⟨hT, hF⟩⟩

theorem certifiedLine_no_false_target (Fidelity : Prop) :
    ¬ Nonempty (CertifiedLine False Fidelity) := by
  rintro ⟨h⟩
  exact h.producer

end MCNF
#print axioms MCNF.certifiedLine_iff
#print axioms MCNF.certifiedLine_no_false_target

namespace MCNF
inductive Domain where
  | rh | grh | ns | ym | hodge | bsd | pnp | beal | mcnf | atk | poincare
  deriving DecidableEq, Repr

/-- The scope is fixed by the caller; evidence must inhabit each indexed target. -/
def RootEvidence (Target Fidelity : Domain → Prop) : Prop :=
  ∀ d : Domain, Nonempty (CertifiedLine (Target d) (Fidelity d))

theorem root_requires_every_target {T F : Domain → Prop} (h : RootEvidence T F) :
    ∀ d, T d ∧ F d := by
  intro d
  exact (certifiedLine_iff (T d) (F d)).mp (h d)

theorem root_blocked_by_refutation {T F : Domain → Prop} (d : Domain) (hn : ¬ T d) :
    ¬ RootEvidence T F := by
  intro h
  exact hn ((root_requires_every_target h d).1)
end MCNF
#print axioms MCNF.root_requires_every_target
#print axioms MCNF.root_blocked_by_refutation

namespace MCNF
theorem rootEvidence_iff (T F : Domain → Prop) :
    RootEvidence T F ↔ ∀ d, T d ∧ F d := by
  constructor
  · exact root_requires_every_target
  · intro h d
    exact (certifiedLine_iff (T d) (F d)).mpr (h d)

theorem root_blocked_by_missing_fidelity {T F : Domain → Prop} (d : Domain) (hn : ¬ F d) :
    ¬ RootEvidence T F := by
  intro h
  exact hn ((root_requires_every_target h d).2)
end MCNF
#print axioms MCNF.rootEvidence_iff
#print axioms MCNF.root_blocked_by_missing_fidelity

namespace MCNF
/-- A candidate must imply the fixed target; proving an unrelated proposition is insufficient. -/
def TransportEvidence (Candidate Target : Prop) : Prop := Candidate ∧ (Candidate → Target)
theorem transport_sound {C T : Prop} (h : TransportEvidence C T) : T := h.2 h.1
theorem transport_root {C T F : Domain → Prop}
    (h : ∀ d, TransportEvidence (C d) (T d) ∧ F d) : RootEvidence T F := by
  apply (rootEvidence_iff T F).mpr
  intro d
  exact ⟨transport_sound (h d).1, (h d).2⟩
end MCNF
#print axioms MCNF.transport_sound
#print axioms MCNF.transport_root

import Mathlib

/-!
# MCNF.EstadoMultiforma — o estado de uma obrigação NÃO é um booleano

Sem `sorry`, sem `axiom`. NÃO compilado (sem Lean/Mathlib na sessão que o gerou):
rode `lake env lean mcnf/EstadoMultiforma.lean`.

Um estado é um VETOR de quatro coordenadas, cada uma com ordem e leis próprias, extraído do
vocabulário que o repositório de fato usa (`status_calculado.json`, `RELATORIO_HONESTO.md`,
`terminal_gates.json`, certificados de CI):

| coord. | valores (0 → topo) | vocabulário do repositório |
|---|---|---|
| `grau : Fin 6` | 0 naoFormalizado · 1 aberto · 2 parcial · 3 condicional · 4 externo · 5 kernel | `PUBLICADA_NAO_FORMALIZADA`/`NAO_EXISTE_NA_MATHLIB`/`SEM_PROVA_NO_KERNEL` · `OPEN_MATH`/`OPEN_BRIDGE` · `PARCIAL_NO_MODELO_DO_LANE`/`PARTE_DO_POSTO_NO_KERNEL` · `CONDITIONAL*`/`CERTIFIED_CONDITIONAL_UNIVERSE` · `PROVED_EXTERNAL`/`EXTERNAL_INTERFACE_*` · `PROVADA_NO_KERNEL`/`PROVED_LEAN`/`CLOSED` |
| `fiel : Fin 3` | 0 sombra · 1 naoConferida · 2 fiel | `RELATORIO_HONESTO.md` |
| `hip : Finset Hip` | hipóteses das quais depende (vazio = incondicional) | "assumindo hipóteses aceitas" |
| `bloqueado : Bool` | `FAIL_CLOSED` | recusa explícita do auditor |

Composição (depender de duas coisas): mínimo no grau e na fidelidade, união das hipóteses,
"ou" no bloqueio. É um semirreticulado com unidade. `Fechado` = kernel ∧ fiel ∧ sem hipóteses ∧
não bloqueado; `distancia` é a medida de progresso e zera exatamente em `Fechado`.

NÃO resolve nada: classifica e propaga estados. Subir de grau exige o artefato correspondente
(portão certificado pelo kernel para `grau = 5`).
-/

namespace MCNF.Multiforma

@[ext] structure Estado (Hip : Type) [DecidableEq Hip] where
  grau : Fin 6
  fiel : Fin 3
  hip : Finset Hip
  bloqueado : Bool

variable {Hip : Type} [DecidableEq Hip]

/-- Nomes dos graus (0..5). -/
def naoFormalizado : Fin 6 := 0
def aberto : Fin 6 := 1
def parcial : Fin 6 := 2
def condicional : Fin 6 := 3
def externo : Fin 6 := 4
def kernel : Fin 6 := Fin.last 5
/-- Nomes da fidelidade (0..2). -/
def sombra : Fin 3 := 0
def naoConferida : Fin 3 := 1
def fiel : Fin 3 := Fin.last 2

/-- Composição: depender de `a` e de `b`. -/
def comp (a b : Estado Hip) : Estado Hip :=
  ⟨min a.grau b.grau, min a.fiel b.fiel, a.hip ∪ b.hip, a.bloqueado || b.bloqueado⟩

/-- Unidade: kernel, fiel, sem hipóteses, não bloqueado. -/
def unidade : Estado Hip := ⟨Fin.last 5, Fin.last 2, ∅, false⟩

theorem comp_comm (a b : Estado Hip) : comp a b = comp b a :=
  Estado.ext (min_comm _ _) (min_comm _ _) (Finset.union_comm _ _) (Bool.or_comm _ _)

theorem comp_assoc (a b c : Estado Hip) : comp (comp a b) c = comp a (comp b c) :=
  Estado.ext (min_assoc _ _ _) (min_assoc _ _ _) (Finset.union_assoc _ _ _)
    (Bool.or_assoc _ _ _)

theorem comp_idem (a : Estado Hip) : comp a a = a :=
  Estado.ext (min_self _) (min_self _) (Finset.union_self _) (Bool.or_self _)

theorem comp_unidade (a : Estado Hip) : comp a unidade = a :=
  Estado.ext (min_eq_left (Fin.le_last _)) (min_eq_left (Fin.le_last _))
    (Finset.union_empty _) (Bool.or_false _)

/-- Fechado = provado no kernel, fiel ao problema oficial, incondicional e não bloqueado. -/
def Fechado (e : Estado Hip) : Prop :=
  e.grau = kernel ∧ e.fiel = fiel ∧ e.hip = ∅ ∧ e.bloqueado = false

private lemma min_eq_last {n : ℕ} (x y : Fin (n + 1)) :
    min x y = Fin.last n ↔ x = Fin.last n ∧ y = Fin.last n := by
  constructor
  · intro h
    exact ⟨le_antisymm (Fin.le_last _) (h ▸ min_le_left x y),
           le_antisymm (Fin.le_last _) (h ▸ min_le_right x y)⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Uma composição só fecha se cada parte fecha. -/
theorem fechado_comp (a b : Estado Hip) :
    Fechado (comp a b) ↔ Fechado a ∧ Fechado b := by
  unfold Fechado comp kernel fiel
  simp only [min_eq_last, Finset.union_eq_empty, Bool.or_eq_false_iff]
  tauto

/-- Sombra nunca fecha (o relatório: provar uma sombra não é fechar o problema). -/
theorem sombra_nao_fecha {e : Estado Hip} (h : e.fiel = sombra) : ¬ Fechado e := by
  intro hc
  have := hc.2.1
  rw [h] at this
  exact absurd this (by decide)

/-- Condicional nunca fecha: sobrou hipótese. -/
theorem condicional_nao_fecha {e : Estado Hip} (h : e.hip ≠ ∅) : ¬ Fechado e :=
  fun hc => h hc.2.2.1

/-- Bloqueado (FAIL_CLOSED) nunca fecha. -/
theorem bloqueado_nao_fecha {e : Estado Hip} (h : e.bloqueado = true) : ¬ Fechado e := by
  intro hc
  have := hc.2.2.2
  rw [h] at this
  exact absurd this (by decide)

/-- Medida de progresso: quanto falta em cada coordenada. -/
def distancia (e : Estado Hip) : ℕ :=
  (5 - e.grau.val) + (2 - e.fiel.val) + e.hip.card + e.bloqueado.toNat

/-- A distância zera exatamente em `Fechado`. -/
theorem distancia_eq_zero_iff (e : Estado Hip) : distancia e = 0 ↔ Fechado e := by
  unfold distancia Fechado kernel fiel
  have h1 := e.grau.isLt
  have h2 := e.fiel.isLt
  constructor
  · intro h
    have a1 : e.grau.val = 5 := by omega
    have a2 : e.fiel.val = 2 := by omega
    have a3 : e.hip.card = 0 := by omega
    have a4 : e.bloqueado.toNat = 0 := by omega
    refine ⟨Fin.ext a1, Fin.ext a2, Finset.card_eq_zero.1 a3, ?_⟩
    cases hb : e.bloqueado
    · rfl
    · rw [hb] at a4
      simp at a4
  · rintro ⟨g, f, hh, hb⟩
    rw [g, f, hh, hb]
    simp

/-- Estado de hoje de uma linha paramétrica sem produtor (ex.: Hodge): aberto, não conferida,
sem hipótese declarada. -/
def hoje : Estado Hip := ⟨aberto, naoConferida, ∅, false⟩

theorem hoje_nao_fecha : ¬ Fechado (hoje : Estado Hip) := by
  intro hc
  have := hc.1
  simp [hoje, aberto, kernel] at this

end MCNF.Multiforma

#print axioms MCNF.Multiforma.fechado_comp
#print axioms MCNF.Multiforma.distancia_eq_zero_iff

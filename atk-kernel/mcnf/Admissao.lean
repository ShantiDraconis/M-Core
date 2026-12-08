import Mathlib

/-!
# MCNF.Admissao — admissão de um produtor ≠ demonstração ≠ certificação

Sem `sorry`, sem `axiom`. NÃO compilado (sem toolchain na sessão que o gerou):
rode `lake env lean mcnf/Admissao.lean`.

Níveis de entrada (REGISTERED → TYPED → BRIDGED → PROVED → CERTIFIED) e classes de obstrução.
Uma `Route C` registra um produtor (`premise`) com a ponte `premise → C`, sem exigir prova da
premissa. O que impede a admissão de virar prova é que `Entrada` só aceita `nivel ≥ proved`
se a premissa estiver provada, e que o fechamento da linha exige `certified`.
-/

namespace MCNF.Admissao

inductive Nivel where
  | registered | typed | bridged | proved | certified
  deriving DecidableEq, Repr

def Nivel.rank : Nivel → ℕ
  | .registered => 0 | .typed => 1 | .bridged => 2 | .proved => 3 | .certified => 4

instance : LE Nivel := ⟨fun a b => a.rank ≤ b.rank⟩
instance (a b : Nivel) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))

/-- Por que um produtor não avançou (em vez de só `False`). -/
inductive Obstrucao where
  | parametroAusente | operacaoIndefinida | ponteAberta | produtorPendente
  | modeloIncompleto | rotaRefutada | rotaSubstituida | provado
  deriving DecidableEq, Repr

/-- Rota registrada: produtor (`premise`) e ponte para o enunciado terminal `C`. -/
structure Route (C : Prop) where
  name : String
  premise : Prop
  transfer : premise → C

/-- Se a premissa está provada, a rota fecha `C`. -/
theorem Route.fecha {C : Prop} (r : Route C) (h : r.premise) : C := r.transfer h

/-- Admissão ≠ demonstração: existe rota registrada para um enunciado FALSO.
Logo a existência de uma `Route C` não é evidência de `C`. -/
theorem admissao_nao_prova : ∃ C : Prop, ¬ C ∧ Nonempty (Route C) :=
  ⟨False, fun h => h, ⟨⟨"vazia", False, fun h => h.elim⟩⟩⟩

/-- Entrada no catálogo: a rota, o nível e a coerência `nivel ≥ proved → premissa provada`. -/
structure Entrada (C : Prop) where
  rota : Route C
  nivel : Nivel
  coerente : Nivel.proved ≤ nivel → rota.premise

/-- Só um nível `≥ proved` fecha `C`. -/
theorem Entrada.fecha {C : Prop} (e : Entrada C) (h : Nivel.proved ≤ e.nivel) : C :=
  e.rota.transfer (e.coerente h)

/-- Uma entrada `registered` existe para qualquer `C`, sem provar nada. -/
def Entrada.registrar {C : Prop} (r : Route C) : Entrada C :=
  ⟨r, .registered, fun h => absurd h (by decide)⟩

/-- Registrar não fecha: o nível `registered` não alcança `proved`. -/
theorem registrar_nao_alcanca_proved {C : Prop} (r : Route C) :
    ¬ (Nivel.proved ≤ (Entrada.registrar r).nivel) := by
  decide

end MCNF.Admissao

#print axioms MCNF.Admissao.admissao_nao_prova
#print axioms MCNF.Admissao.registrar_nao_alcanca_proved

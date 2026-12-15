import Mathlib

/-!
# MCNF.EstadoClasse — `unresolved` e `resolved` como classe numérica com vetor, leis e limite

Sem `sorry`, sem `axiom`. NÃO compilado (sem Lean/Mathlib na sessão que o gerou):
rode `lake env lean mcnf/EstadoClasse.lean`.

Um estado de linha é um `Bool` (`false` = unresolved, `true` = resolved), que é um semianel
(`&&` = produto, `||` = máximo) e uma álgebra booleana. O estado das 7 linhas é um vetor
`Fin 7 → Bool`, também álgebra booleana (ordem ponto a ponto). A "tendência a resolved" é a
convergência de `unresolvedCount` ao longo de uma sequência MONÓTONA de estados.

O que isto NÃO faz: não resolve nada. Marcar uma coordenada `true` continua exigindo o portão
certificado pelo kernel; a classe só mede e propaga o estado.
-/

open Filter Topology

namespace MCNF.EstadoClasse

/-- Valor numérico de um estado: `unresolved ↦ 0`, `resolved ↦ 1`. -/
def valor (b : Bool) : ℕ := b.toNat

/-- Leis do semianel: o produto é `&&`, a soma "ou" é o máximo. -/
theorem valor_and (a b : Bool) : valor (a && b) = valor a * valor b := by
  cases a <;> cases b <;> decide

theorem valor_or (a b : Bool) : valor (a || b) = max (valor a) (valor b) := by
  cases a <;> cases b <;> decide

theorem valor_mono {a b : Bool} (h : a ≤ b) : valor a ≤ valor b := by
  cases a <;> cases b <;> first | decide | exact absurd h (by decide)

/-- Vetor de estado das sete linhas. -/
abbrev Vec := Fin 7 → Bool

/-- Quantas linhas ainda estão `unresolved`. -/
def unresolvedCount (v : Vec) : ℕ :=
  (Finset.univ.filter fun i => v i = false).card

/-- `unresolvedCount = 0` ⇔ todas as linhas resolved. -/
theorem count_eq_zero_iff (v : Vec) :
    unresolvedCount v = 0 ↔ v = fun _ => true := by
  unfold unresolvedCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    have := h (Finset.mem_univ i)
    simpa using this
  · intro h i _
    simp [h]

/-- Resolver mais linhas nunca aumenta o que falta: `unresolvedCount` é antitônica. -/
theorem count_antitone {v w : Vec} (h : v ≤ w) :
    unresolvedCount w ≤ unresolvedCount v := by
  unfold unresolvedCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hv := h i
  rw [hi] at hv
  cases hvi : v i
  · rfl
  · rw [hvi] at hv
    exact absurd hv (by decide)

/-- Raiz final: todas as linhas resolved ⇔ ínfimo do vetor é `⊤`. -/
theorem inf_resolved_iff (v w : Vec) : v ⊓ w = ⊤ ↔ v = ⊤ ∧ w = ⊤ :=
  inf_eq_top_iff

/-- Tendência: ao longo de uma sequência monótona de estados, o que falta converge (em ℕ). -/
theorem tende_a_resolved (s : ℕ → Vec) (hs : Monotone s) :
    ∃ m : ℕ, Tendsto (fun n => unresolvedCount (s n)) atTop (𝓝 m) :=
  ⟨_, tendsto_atTop_ciInf (fun _ _ hab => count_antitone (hs hab))
      ⟨0, by rintro _ ⟨n, rfl⟩; exact Nat.zero_le _⟩⟩

/-- O limite só é `0` (tudo resolved) se algum estado da sequência já for `⊤`, pois em ℕ
a convergência para `0` força `unresolvedCount = 0` a partir de algum `n`. -/
theorem limite_zero_implica_resolved (s : ℕ → Vec)
    (h : Tendsto (fun n => unresolvedCount (s n)) atTop (𝓝 0)) :
    ∃ n, s n = fun _ => true := by
  have hev : ∀ᶠ n in atTop, unresolvedCount (s n) = 0 :=
    h ((isOpen_discrete ({0} : Set ℕ)).mem_nhds (Set.mem_singleton 0))
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨n, (count_eq_zero_iff (s n)).1 hn⟩

/-- Estado registrado hoje: nenhuma linha resolved. -/
def hoje : Vec := fun _ => false

theorem hoje_count : unresolvedCount hoje = 7 := by
  unfold unresolvedCount hoje
  decide

end MCNF.EstadoClasse

#print axioms MCNF.EstadoClasse.tende_a_resolved
#print axioms MCNF.EstadoClasse.count_eq_zero_iff

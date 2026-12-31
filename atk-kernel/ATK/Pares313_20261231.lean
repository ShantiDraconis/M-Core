import ATK.RHJanelasDefeito20261231

-- Serve a: auditoria dos 1.245 pares do M-private #313 (rh, bsd, pnp). Sem baixa.

/-! # Pares do #313: as relações lógicas que o kernel prova

Os 1.245 pares do hipergrafo esparso (M-private #313) ligam linhas que compartilham declaração auditada.
Compartilhar material não é implicação. Este arquivo prova as únicas formas de relação que aparecem nos
pares e que o kernel decide sem as definições de origem:

* `naReta_sub` (novo): janela contida ⇒ `NaReta` herdada. Instância `jc_implica_meia`:
  `JC` (janela `(…342 471, …822 471]`, linha #1 do registro) ⇒ janela `(…342 471, …342 471,5]` (linha #1498).
  Esse par não está entre os 1.245 (a linha #1 não está ativa).
* Composição de janelas adjacentes: `ATK.RHJanelas.naReta_trans`, `rhate_estende`, `D_add` (#513).
* `exclusao_valor`: `f a = u → u ≠ v → ¬ f a = v` (pares rank 0 / rank 1 e raiz +1 / raiz −1 de BSD).
* `negacao_igualdade`: `A = B ↔ ¬ A ≠ B` (par `ClassP ≠ ClassNP` / `ClassP = ClassNP` de P vs NP).
-/

namespace ATK.Pares313
open ATK.RHJanelas

/-- Janela contida herda `NaReta`. -/
theorem naReta_sub {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) (h : NaReta a b) : NaReta c d := by
  intro s ⟨hz, h1, h2⟩
  exact h s ⟨hz, lt_of_le_of_lt hac h1, h2.trans hdb⟩

/-- `JC` ⇒ janela `(3 000 175 342 471, 3 000 175 342 471,5]`. -/
theorem jc_implica_meia (h : JC) : NaReta 3000175342471 (3000175342471 + 1 / 2) :=
  naReta_sub le_rfl (by norm_num) h

theorem exclusao_valor {α β : Type*} (f : α → β) (a : α) {u v : β} (huv : u ≠ v) :
    f a = u → ¬ f a = v := fun h1 h2 => huv (h1.symm.trans h2)

theorem exclusao_rank {α : Type*} (f : α → ℕ) (a : α) : f a = 0 → ¬ f a = 1 :=
  exclusao_valor f a (by decide)

theorem exclusao_raiz {α : Type*} (f : α → ℤ) (a : α) : f a = 1 → ¬ f a = -1 :=
  exclusao_valor f a (by decide)

theorem negacao_igualdade {γ : Type*} (A B : γ) : A = B ↔ ¬ A ≠ B := not_not.symm

#print axioms naReta_sub
#print axioms jc_implica_meia
#print axioms exclusao_valor
#print axioms exclusao_rank
#print axioms exclusao_raiz
#print axioms negacao_igualdade
end ATK.Pares313

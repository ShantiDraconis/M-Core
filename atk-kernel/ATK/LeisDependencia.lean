import Mathlib.Data.Nat.ModEq

/-!
# Leis de redução de dependências

Operadores lógicos que o motor aplica ao grafo de raízes do registro mestre antes de tentar
provar uma raiz. Cada lei diz quando duas raízes são a mesma pergunta, quando uma raiz é
dominada por outra, ou quando a hipótese de um consumidor já é dispensável. Nenhuma lei
prova uma hipótese aberta: elas só reduzem o número de perguntas distintas.

* `dual`: `(∀ r, P r → False) ↔ ¬ ∃ r, P r`. Uma raiz "eliminador" e a raiz "anti" da mesma
  família são uma única pergunta (linhas 1479/1704, …, 1483/1712).
* `bifurcacao`: classicamente uma das duas vale; o par é uma bifurcação, não duas raízes.
* `transporte`, `dominacao`: se `H → H'` e os dois consumidores concluem `C`, a raiz `H` é
  dominada por `H'` (só `H'` precisa ser provada).
* `equivalencia`: hipóteses equivalentes formam uma classe com um único representante.
* `instancia`: um consumidor paramétrico com a hipótese provada no parâmetro usado
  (linhas 1884, 1887 em `n = 7`).
* `redundante`: se a conclusão já está provada, a hipótese do consumidor é dispensável
  (linha 1097).
* `particao`: eliminadores por família compõem um eliminador total quando as famílias
  cobrem todos os candidatos (forma geral de `ATK_all_seven_eliminate_reduced`).
* `compressao`: numa conjunção de hipóteses, as já provadas saem e sobra o resíduo.
-/

namespace ATK.LeisDependencia

universe u

section Familias
variable {α : Sort u} (P : α → Prop)

/-- Raiz "eliminador" de uma família. -/
def Eliminador : Prop := ∀ r, P r → False

/-- Raiz "anti" (existe candidato na família). -/
def Anti : Prop := ∃ r, P r

theorem dual : Eliminador P ↔ ¬ Anti P := by
  unfold Eliminador Anti; exact ⟨fun h ⟨r, hr⟩ => h r hr, fun h r hr => h ⟨r, hr⟩⟩

theorem anti_iff_not_eliminador : Anti P ↔ ¬ Eliminador P := by
  rw [dual, not_not]

theorem bifurcacao : Eliminador P ∨ Anti P := by
  by_cases h : Anti P
  · exact Or.inr h
  · exact Or.inl ((dual P).mpr h)

/-- O consumidor `*_inconsistent` só usa a contradição entre as duas raízes. -/
theorem inconsistente (hE : Eliminador P) (hA : Anti P) : False :=
  (dual P).mp hE hA

end Familias

section Transporte
variable {H H' C : Prop}

theorem transporte (hHH' : H → H') (hC : H' → C) : H → C := fun h => hC (hHH' h)

/-- Raiz dominada: quem prova a mais fraca `H'` fecha o consumidor de `H`. -/
theorem dominacao (_hHH' : H → H') (hC : H' → C) (hH' : H') : C := hC hH'

theorem equivalencia (e : H ↔ H') : (H → C) ↔ (H' → C) :=
  ⟨fun h h' => h (e.mpr h'), fun h h0 => h (e.mp h0)⟩

theorem redundante (hC : C) : H → C := fun _ => hC

end Transporte

section Instancia
variable {ι : Sort u} {Hyp Concl : ι → Prop}

theorem instancia (cons : ∀ i, Hyp i → Concl i) (i : ι) (h : Hyp i) : Concl i := cons i h

end Instancia

section Particao
variable {α : Sort u} {k : ℕ} (fam : Fin k → α → Prop)

/-- Eliminadores por família compõem eliminador total se as famílias cobrem tudo. -/
theorem particao (cobre : ∀ r, ∃ i, fam i r) (elim : ∀ i, Eliminador (fam i)) :
    α → False := by
  intro r; obtain ⟨i, hi⟩ := cobre r; exact elim i r hi

/-- Resíduo da partição: com as famílias `S` já eliminadas, basta eliminar as outras. -/
theorem particao_residuo (S : Fin k → Prop) (cobre : ∀ r, ∃ i, fam i r)
    (feitas : ∀ i, S i → Eliminador (fam i)) (resto : ∀ i, ¬ S i → Eliminador (fam i)) :
    α → False := by
  refine particao fam cobre fun i => ?_
  by_cases h : S i
  · exact feitas i h
  · exact resto i h

end Particao

section Compressao

/-- Conjunção de uma lista de hipóteses. -/
def Todas : List Prop → Prop
  | [] => True
  | h :: t => h ∧ Todas t

theorem todas_append (l m : List Prop) : Todas (l ++ m) ↔ Todas l ∧ Todas m := by
  induction l with
  | nil => simp [Todas]
  | cons h t ih => simp only [List.cons_append, Todas, ih, and_assoc]

/-- Compressão de cadeia: `H₁ ∧ … ∧ Hₙ ⇒ P` com as hipóteses `l` provadas reduz a `m ⇒ P`. -/
theorem compressao {P : Prop} (l m : List Prop) (cadeia : Todas (l ++ m) → P)
    (provadas : Todas l) : Todas m → P :=
  fun hm => cadeia ((todas_append l m).mpr ⟨provadas, hm⟩)

end Compressao

end ATK.LeisDependencia

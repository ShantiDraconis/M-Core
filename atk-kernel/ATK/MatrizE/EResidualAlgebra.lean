import ATK.MatrizE.EDependencyReduction
/-! # Matriz E · álgebra de resíduos

* `residuo_monotono`: fechar um resíduo fecha todo sub-resíduo.
* `residuo_exato`: se `H ∧ R ⇒ G` e `G ⇒ R`, então, sob `H`, o resíduo `R` é exatamente `G` — reduzir a `R` não
  ganha nada se `R` for necessário (é o que acontece com as folhas: cada resíduo ainda equivale ao problema).
* `sem_prova_por_reflexividade`: equivalência reflexiva sozinha não prova nada (`False ↔ False`).
-/
namespace ATK.MatrizE

theorem residuo_monotono {α : Type*} {R R' : Set α} {P : α → Prop} (hsub : R' ⊆ R)
    (h : ∀ x ∈ R, P x) : ∀ x ∈ R', P x := fun x hx => h x (hsub hx)

theorem residuo_exato {H R G : Prop} (hsuf : H → R → G) (hnec : G → R) (hH : H) : R ↔ G :=
  ⟨hsuf hH, hnec⟩

theorem sem_prova_por_reflexividade : ¬ (∀ P : Prop, (P ↔ P) → P) :=
  fun h => h False Iff.rfl

#print axioms residuo_monotono
#print axioms residuo_exato
#print axioms sem_prova_por_reflexividade
end ATK.MatrizE

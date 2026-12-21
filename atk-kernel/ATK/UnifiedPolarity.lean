import ATK.ClosureLinks

namespace ATK.ClosureLinks

def transferOutcome {P Q : Prop} (h : P ↔ Q) :
    Outcome P → Outcome Q
  | .proved p => .proved (h.mp p)
  | .refuted np => .refuted (fun q => np (h.mpr q))

theorem exclusive {P : Prop} (p : P) (np : P → False) :
    False := np p

def transferTerminal {P Q : Fin 7 → Prop}
    (h : ∀ i, P i ↔ Q i)
    (w : TerminalWitness P) : TerminalWitness Q :=
  fun i => transferOutcome (h i) (w i)

end ATK.ClosureLinks

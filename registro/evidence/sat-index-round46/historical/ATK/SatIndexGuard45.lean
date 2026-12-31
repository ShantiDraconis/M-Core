import ATK.SatNPMaquina

namespace ATK.SatIndexGuard45
open ATK.SatNPMaquina ATK.SatNPSemantica

/-- The index check accepts exactly the canonical bit lists, including zero. -/
theorem guard_iff_canon (l : List Bool) :
    (l.map (fun b => (false,b))).reverse.head?.all (· = (false,true)) = true ↔ Canon l := by
  constructor
  · intro h
    exact canon_of_head l (by simpa using h)
  · intro h
    rw [List.head?_reverse, List.getLast?_map]
    rcases h with h | h <;> simp [h]

theorem guard_false_of_noncanonical (l : List Bool) (h : ¬ Canon l) :
    (l.map (fun b => (false,b))).reverse.head?.all (· = (false,true)) = false := by
  cases he : (l.map (fun b => (false,b))).reverse.head?.all (· = (false,true)) with
  | false => rfl
  | true => exact False.elim (h ((guard_iff_canon l).mp he))

/-- Replay both original transition consumers in one unconditional total rule. -/
theorem ix_fim_total (inp : List Bool) (T X C D I J : List Sym) (fr cs al p v res : Bool) :
    step (cfg .ix (E fr cs al p v res) ⟨inp,T,sL :: X,C,D,I,J⟩) =
      if I.head?.all (· = (false,true)) then
        some (cfg .en (E fr cs al p false false) ⟨inp,T,X,C,D,I,J⟩)
      else some (cfg .dx init ⟨inp,T,X,C,D,I,J⟩) := by
  cases h : I.head?.all (· = (false,true)) with
  | false => simpa [h] using ix_fim_bad inp T X C D I J fr cs al p v res h
  | true => simpa [h] using ix_fim_ok inp T X C D I J fr cs al p v res h

/-- Each natural-number literal index supplies the exact successful branch input. -/
theorem ix_fim_natural (inp : List Bool) (T X C D J : List Sym) (i : ℕ)
    (fr cs al p v res : Bool) :
    step (cfg .ix (E fr cs al p v res) ⟨inp,T,sL :: X,C,D,idxSym i,J⟩) =
      some (cfg .en (E fr cs al p false false) ⟨inp,T,X,C,D,idxSym i,J⟩) :=
  ix_fim_ok inp T X C D (idxSym i) J fr cs al p v res (bitsSym_reverse_head i)

/-- Malformed encodings supply the exact rejecting branch input, not a
postulated false boolean. -/
theorem ix_fim_noncanonical (inp : List Bool) (T X C D J : List Sym) (l : List Bool)
    (fr cs al p v res : Bool) (h : ¬ Canon l) :
    step (cfg .ix (E fr cs al p v res)
      ⟨inp,T,sL :: X,C,D,(l.map (fun b => (false,b))).reverse,J⟩) =
      some (cfg .dx init ⟨inp,T,X,C,D,(l.map (fun b => (false,b))).reverse,J⟩) :=
  ix_fim_bad inp T X C D ((l.map (fun b => (false,b))).reverse) J fr cs al p v res
    (guard_false_of_noncanonical l h)

end ATK.SatIndexGuard45

#print axioms ATK.SatIndexGuard45.guard_iff_canon
#print axioms ATK.SatIndexGuard45.guard_false_of_noncanonical
#print axioms ATK.SatIndexGuard45.ix_fim_total
#print axioms ATK.SatIndexGuard45.ix_fim_natural
#print axioms ATK.SatIndexGuard45.ix_fim_noncanonical
#print axioms ATK.SatNPMaquina.sat_em_NP

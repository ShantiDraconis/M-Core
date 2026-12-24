import Lean

/-!
# Auditoria de axiomas de um módulo (meta-programa; não faz parte da biblioteca certificada)

`#auditoria_mod M` imprime, para cada teorema declarado no módulo `M` (já importado), a linha
`TEOREMA <OK|PROIBIDO> <nome> <axiomas>` via `Lean.collectAxioms`, como `#auditoria_atk`, mas só
para as constantes daquele módulo. Usado por `audit-full.sh` nos módulos que nenhum alvo do Lake importa.
-/
open Lean Elab Command

def atkPermitidosMod : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#auditoria_mod " m:ident : command => do
  let env ← getEnv
  let some idx := env.getModuleIdx? m.getId | throwError "modulo nao importado"
  let mut ok := 0
  let mut bad := 0
  for (n, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx && !n.isInternal then
      match ci with
      | .thmInfo _ =>
          let a ← liftCoreM <| Lean.collectAxioms n
          let proib := a.toList.filter (fun x => !atkPermitidosMod.contains x)
          if proib.isEmpty then ok := ok + 1 else bad := bad + 1
          IO.println s!"TEOREMA\t{if proib.isEmpty then "OK" else "PROIBIDO"}\t{n}\t{a.toList}"
      | .axiomInfo _ => IO.println s!"AXIOMA_ATK\t{n}"
      | _ => pure ()
  IO.println s!"RESUMO_MODULO\t{m.getId}\tok={ok}\tproibidos={bad}"


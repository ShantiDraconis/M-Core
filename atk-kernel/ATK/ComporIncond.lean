import Lean

/-!
# ATK — Composição de elos condicionais com hipóteses já provadas (classe 1)

`compor_incond T com p₁ … pₙ` cria a declaração `ATK.Incondicionais.<resto do nome de T>` (para
`T = ATK.<resto>`): o mesmo teorema `T` com cada premissa **fechada** (que não menciona variável
ligada antes dela) cujo enunciado é definicionalmente igual (transparência redutível) ao de algum
`pᵢ` substituída pela prova `pᵢ`. As demais premissas continuam como hipóteses.

O termo é `fun xs => T xs[pᵢ/premissa]` e o tipo é inferido; o kernel confere a declaração ao
adicioná-la (`addDecl`). Nada aqui introduz axioma: os axiomas do resultado são os de `T` e dos `pᵢ`.

`tipoComposto` é a mesma substituição, só para calcular o enunciado (usada por
`scripts/ClassesHipoteses.lean` para saber se a composição já existe no ambiente).
-/

namespace ATK.ComporIncond

open Lean Elab Command Meta

/-- Valor e tipo da composição de `alvo` com as provas `provas`; devolve também as provas usadas. -/
def compor (alvo : Name) (provas : Array Name) : MetaM (Expr × Expr × Array Name) := do
  let ci ← getConstInfo alvo
  let us := ci.levelParams.map Level.param
  forallTelescope ci.type fun xs _ => do
    let mut args : Array Expr := #[]
    let mut manter : Array Expr := #[]
    let mut tirados : Array Expr := #[]
    let mut termos : Array Expr := #[]
    let mut usadas : Array Name := #[]
    for i in [:xs.size] do
      let x := xs[i]!
      let t ← instantiateMVars (← inferType x)
      let mut achou : Option Name := none
      if (← isProp t) then
        let anteriores := xs.extract 0 i
        unless t.hasAnyFVar (fun f => anteriores.any (·.fvarId! == f)) do
          for p in provas do
            let pci ← getConstInfo p
            if pci.levelParams.isEmpty then
              if (← withReducible (isDefEq pci.type t)) then
                achou := some p
                break
      match achou with
      | some p =>
        args := args.push (mkConst p)
        tirados := tirados.push x
        termos := termos.push (mkConst p)
        usadas := usadas.push p
      | none =>
        args := args.push x
        manter := manter.push x
    let corpo := mkAppN (mkConst alvo us) args
    let val ← mkLambdaFVars manter corpo
    let val := val.replaceFVars tirados termos
    let tipo ← instantiateMVars (← inferType val)
    return (val, tipo, usadas)

/-- Só o enunciado composto (para o classificador). -/
def tipoComposto (alvo : Name) (provas : Array Name) : MetaM (Option Expr) := do
  let (_, tipo, usadas) ← compor alvo provas
  return if usadas.isEmpty then none else some tipo

/-- Nome da versão composta: `ATK.X.y ↦ ATK.Incondicionais.X.y`. -/
def nomeComposto (alvo : Name) : Name :=
  alvo.replacePrefix `ATK `ATK.Incondicionais

elab "compor_incond " alvo:ident " com " provas:ident+ : command => do
  let alvoN ← liftCoreM <| realizeGlobalConstNoOverload alvo
  let provasN ← liftCoreM <| provas.mapM fun p => realizeGlobalConstNoOverload p
  liftTermElabM do
    let ci ← getConstInfo alvoN
    let (val, tipo, usadas) ← compor alvoN provasN
    if usadas.isEmpty then
      throwError "nenhuma premissa fechada de {alvoN} coincide com as provas dadas"
    if tipo.hasFVar || tipo.hasMVar then
      throwError "enunciado composto de {alvoN} ficou com variáveis livres"
    let nome := nomeComposto alvoN
    addDecl (Declaration.thmDecl
      { name := nome, levelParams := ci.levelParams, type := tipo, value := val })
    logInfo m!"{nome} : {tipo}\n  (premissas descarregadas com {usadas})"

end ATK.ComporIncond

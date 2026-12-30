import ATK.FinalRootSpec
import ATK.TerminalReductionDelta
import ATK.CadeiaCompleta
open Lean Meta Elab Command

/-- Escapa texto para JSON. -/
def jesc (s : String) : String :=
  "\"" ++ (s.foldl (fun acc c => acc ++ match c with
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => " " | c => c.toString) "") ++ "\""

/-- Premissas `Prop` explícitas e conclusão de um teorema, depois de abrir os binders. -/
def premissasEConclusao (t : Expr) : MetaM (Array Expr × Expr) := do
  let (xs, bis, concl) ← forallMetaTelescopeReducing t
  let mut ps := #[]
  for x in xs, bi in bis do
    if bi.isExplicit then
      let ty ← instantiateMVars (← inferType x)
      if ← isProp ty then ps := ps.push x
  return (ps, concl)

run_cmd liftTermElabM do
  let env ← getEnv
  -- folhas: os 14 campos de `LacunasQ H Y`, com H Y genéricos
  let lac := ``ATK.ClosedMathReal.LacunasQ
  let some info := getStructureInfo? env lac | throwError "sem LacunasQ"
  let ci ← getConstInfo lac
  -- abrir H Y como variáveis
  let res ← forallTelescope ci.type fun params _ => do
    let mut campos : Array String := #[]
    for f in info.fieldNames do
      let proj := lac ++ f
      let pty ← inferType (mkAppN (mkConst proj (ci.levelParams.map mkLevelParam)) (params.push (← mkFreshExprMVar (mkAppN (mkConst lac (ci.levelParams.map mkLevelParam)) params))))
      let leaf ← instantiateMVars pty
      let leafPP := toString (← ppExpr leaf)
      -- varrer teoremas ATK cuja conclusão é a folha
      let mut cands : Array String := #[]
      let mut equivs : Array String := #[]
      let genericos : List Name := [``ATK.Indeterminacy.Certificado.prova, ``ATK.ClosureLinks.compose]
      for (n, c) in env.constants.toList do
        unless (`ATK).isPrefixOf n do continue
        unless c matches .thmInfo _ do continue
        if n.isInternal || genericos.contains n then continue
        if (lac).isPrefixOf n || (`ATK.CadeiaCompleta.Pontes).isPrefixOf n then continue
        -- equivalências `folha ↔ X` ou `X ↔ folha`
        let eq ← withNewMCtxDepth do
          try
            let (_, concl) ← premissasEConclusao c.type
            match concl.iff? with
            | some (a, b) =>
              if ← withTransparency .instances (isDefEq a leaf) then return some (n, b)
              else if ← withTransparency .instances (isDefEq b leaf) then return some (n, a)
              else return none
            | none => return none
          catch _ => return none
        if let some (en, other) := eq then
          let o ← instantiateMVars other
          equivs := equivs.push ("{" ++ jesc "teorema" ++ ":" ++ jesc en.toString ++ "," ++ jesc "equivalente_a" ++ ":" ++ jesc (toString (← ppExpr o)) ++ "}")
        let ok ← withNewMCtxDepth <| withTransparency .instances do
          try
            let (ps, concl) ← premissasEConclusao c.type
            if ← isDefEq concl leaf then
              let mut pss : Array String := #[]
              for p in ps do
                let pt ← instantiateMVars (← inferType p)
                let igual ← isDefEq pt leaf
                let txt ← if igual then pure "<a própria folha>" else (do return toString (← ppExpr pt))
                pss := pss.push txt
              return some (jesc n.toString ++ ":[" ++ String.intercalate "," (pss.toList.map jesc) ++ "]")
            else return none
          catch _ => return none
        if let some s := ok then cands := cands.push s
      campos := campos.push ("{" ++ jesc "campo" ++ ":" ++ jesc f.toString ++ "," ++ jesc "folha" ++ ":" ++ jesc leafPP
        ++ "," ++ jesc "fechadores" ++ ":{" ++ String.intercalate "," cands.toList ++ "}"
        ++ "," ++ jesc "equivalencias" ++ ":[" ++ String.intercalate "," equivs.toList ++ "]}")
    return campos
  IO.FS.writeFile "../registro/oraculo/folhas.json" ("[" ++ String.intercalate ",\n" res.toList ++ "]")
  logInfo m!"{res.size} campos"

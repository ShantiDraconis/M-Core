import ATK.FinalCertificate

/-!
Mapa cruzado prova/refutação, gerado do grafo de dependências do kernel (não à mão).

Para cada linha, coleta o fecho transitivo das constantes `ATK.*` usadas pelo ramo de prova e
pelo ramo de refutação, e imprime em JSON: comuns aos dois ramos, exclusivos da prova,
exclusivos da refutação. Uso (em atk-kernel/):

    lake env lean scripts/CrossMap.lean > ../registro/CROSS_MAP_PROVA_REFUTACAO.json
-/

open Lean Elab Command

/-- Fecho transitivo das constantes com prefixo `ATK` a partir de `root`. -/
def atkClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  while stack.size > 0 do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    if !(`ATK).isPrefixOf n then continue
    seen := seen.insert n
    match env.find? n with
    | some ci =>
      let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for c in used do stack := stack.push c
    | none => pure ()
  return seen

def jsonArr (xs : Array Name) : String :=
  "[" ++ ", ".intercalate (xs.toList.map fun n => "\"" ++ n.toString ++ "\"") ++ "]"

def lanes : List (String × Name × Name) :=
  [("RH (O1m)", ``ATK.UnifiedObligations.rh_lado_prova, ``ATK.UnifiedObligations.rh_lado_refutacao),
   ("O1", ``ATK.UnifiedObligations.O1_implica_rh, ``ATK.UnifiedObligations.nao_rh_refuta_O1),
   ("Beal (O2)", ``ATK.UnifiedObligations.O2_lado_prova, ``ATK.UnifiedObligations.O2_lado_refutacao),
   ("NS comparação (O3)", ``ATK.UnifiedObligations.ns_regime_abaixo,
     ``ATK.UnifiedObligations.ns_regime_acima)]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut parts : Array String := #[]
  for (lane, pr, rf) in lanes do
    let a := atkClosure env pr
    let b := atkClosure env rf
    let sortN (s : Array Name) := s.qsort (fun x y => x.toString < y.toString)
    let common := sortN (a.toArray.filter b.contains)
    let onlyP := sortN (a.toArray.filter fun n => !b.contains n)
    let onlyR := sortN (b.toArray.filter fun n => !a.contains n)
    parts := parts.push <|
      "  {\"linha\": \"" ++ lane ++ "\", \"ramo_prova\": \"" ++ pr.toString ++
      "\", \"ramo_refutacao\": \"" ++ rf.toString ++ "\",\n   \"n_comuns\": " ++
      toString common.size ++ ", \"n_so_prova\": " ++ toString onlyP.size ++
      ", \"n_so_refutacao\": " ++ toString onlyR.size ++
      ",\n   \"comuns\": " ++ jsonArr common ++ ",\n   \"so_prova\": " ++ jsonArr onlyP ++
      ",\n   \"so_refutacao\": " ++ jsonArr onlyR ++ "}"
  IO.println ("{\"schema\": \"mcore.cross-map.v1\", \"gerado_por\": \"atk-kernel/scripts/CrossMap.lean\",\n \"linhas\": [\n" ++ ",\n".intercalate parts.toList ++ "\n]}")

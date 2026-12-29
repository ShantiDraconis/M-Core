import ATK.Oraculo.FolhasArquivos20261229
import ATK.Oraculo.Folhas20261229
open Lean Meta Elab Command

/-- fecho de constantes do ENUNCIADO: segue tipos e valores de definições, nunca provas. -/
partial def fecho (env : Environment) (raiz : Array Name) : NameSet := Id.run do
  let mut vis : NameSet := {}
  let mut pilha := raiz.toList
  while !pilha.isEmpty do
    match pilha with
    | [] => break
    | n :: rest =>
      pilha := rest
      if vis.contains n then continue
      vis := vis.insert n
      match env.find? n with
      | none => pure ()
      | some ci =>
        let mut cs := ci.type.getUsedConstants
        match ci with
        | .defnInfo d => cs := cs ++ d.value.getUsedConstants
        | .inductInfo i => for c in i.ctors do cs := cs.push c
        | .ctorInfo c => cs := cs.push c.induct
        | _ => pure ()
        for c in cs do
          if !vis.contains c then pilha := c :: pilha
  return vis

elab "#fecho" : command => do
  let env ← getEnv
  let some ci := env.find? `ATK.Oraculo.FolhasAbertas | throwError "sem estrutura"
  let some info := getStructureInfo? env `ATK.Oraculo.FolhasAbertas | throwError "sem info"
  let mut linhas : Array String := #[]
  for f in info.fieldNames do
    let proj := `ATK.Oraculo.FolhasAbertas ++ f
    let some pci := env.find? proj | continue
    let raiz ← liftTermElabM <| forallTelescope pci.type fun _ body => pure body.getUsedConstants
    let cs := fecho env (raiz.filter (· != `ATK.Oraculo.FolhasAbertas))
    let atk := cs.toList.filter (fun n => (`ATK).isPrefixOf n)
    let mods := atk.filterMap (fun n => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!)
    let modsU := mods.eraseDups
    linhas := linhas.push s!"FOLHA {f} constantes={cs.size} atk={atk.length} modulos={modsU.length}"
    for n in atk do
      let m := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
      linhas := linhas.push s!"C {f}\t{n}\t{m.getD .anonymous}"
  -- truncamentos no fecho de todas as folhas
  let mut todos : NameSet := {}
  for f in info.fieldNames do
    let proj := `ATK.Oraculo.FolhasAbertas ++ f
    let some pci := env.find? proj | continue
    let raiz ← liftTermElabM <| forallTelescope pci.type fun _ body => pure body.getUsedConstants
    for c in (fecho env (raiz.filter (· != `ATK.Oraculo.FolhasAbertas))).toList do todos := todos.insert c
  let marcas : List Name := [`Float, `OfScientific.ofScientific, `Finset.range, `List.range, `Nat.fold, `Float.ofScientific, `Real.pi_gt_d2, `Finset.Icc, `Finset.Ico]
  for c in todos.toList do
    let some ci := env.find? c | continue
    let mut es := #[ci.type]
    if let .defnInfo d := ci then es := es.push d.value
    for e in es do
      for m in marcas do
        if e.getUsedConstants.contains m then
          let mo := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
          linhas := linhas.push s!"T\t{m}\t{c}\t{mo.getD .anonymous}"
  linhas := linhas.push s!"TOTAL {todos.size}"
  IO.FS.writeFile "/tmp/aud/fecho.tsv" (String.intercalate "\n" linhas.toList)
  logInfo m!"ok {linhas.size}"

#fecho

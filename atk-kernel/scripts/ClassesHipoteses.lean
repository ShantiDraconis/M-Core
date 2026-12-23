/-
Classificação das hipóteses dos elos condicionais (pedido de 23/12/2026).

Uso (gerado por FINAL_ROOT/gerador/gen_final_root.py classes, que escreve os `import`):
  CLASSES_IN=<nomes.txt> CLASSES_OUT=<saida.json> lake env lean <este arquivo com imports>

Para cada teorema, abre o tipo (`forallTelescopeReducing`) e separa as premissas `Prop`:
* `parametro`: a premissa menciona variáveis ligadas antes dela (ex.: `0 < ε`, `StrictMono I`);
  é parte do enunciado quantificado, não uma lacuna;
* `fechada`: a premissa não menciona nenhuma variável ligada — é uma afirmação sobre o mundo
  (ex.: `ATK.LigacaoBSD.MordellWeil`, `RiemannHypothesis`). Para cada uma, procura no ambiente
  um teorema com o mesmo enunciado (mesma constante de cabeça e `isDefEq` redutível) e só axiomas
  padrão: se achar, é classe 1 (já provada no kernel).
-/
import Lean
import ATK.ComporIncond
open Lean Elab Command Meta

def padraoAxC : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Índice por hash do enunciado (alfa-equivalência), para achar composições já existentes. -/
def indiceTipos (env : Environment) : Std.HashMap UInt64 (Array Name) := Id.run do
  let mut m : Std.HashMap UInt64 (Array Name) := {}
  for (n, ci) in env.constants.toList do
    if let .thmInfo t := ci then
      if !n.isInternal then
        m := m.insert t.type.hash ((m.getD t.type.hash #[]).push n)
  return m

/-- Índice: constante de cabeça do enunciado ↦ teoremas com esse enunciado fechado. -/
def indiceProvas (env : Environment) : Std.HashMap Name (Array Name) := Id.run do
  let mut m : Std.HashMap Name (Array Name) := {}
  for (n, ci) in env.constants.toList do
    if let .thmInfo t := ci then
      if t.levelParams.isEmpty && !n.isInternal then
        if let some h := t.type.getAppFn.constName? then
          m := m.insert h ((m.getD h #[]).push n)
  return m

elab "#classificar_hipoteses" : command => do
  let some src := (← IO.getEnv "CLASSES_IN") | throwError "falta CLASSES_IN"
  let some dst := (← IO.getEnv "CLASSES_OUT") | throwError "falta CLASSES_OUT"
  let nomes := ((← IO.FS.readFile src).splitOn "\n").filter (· ≠ "")
  let env ← getEnv
  let idx := indiceProvas env
  let idxT := indiceTipos env
  let mut out : Array Json := #[]
  for s in nomes do
    let n := s.toName
    let some ci := env.find? n | do
      out := out.push (Json.mkObj [("teorema", toJson s), ("existe", toJson false)])
    let prem ← liftTermElabM <| forallTelescopeReducing ci.type fun xs _ => do
      let mut ps : Array Json := #[]
      for i in [:xs.size] do
        let x := xs[i]!
        let t ← instantiateMVars (← inferType x)
        unless (← isProp t) do continue
        if (← x.fvarId!.getBinderInfo).isInstImplicit then continue
        let anteriores := xs.extract 0 i
        let depende := t.hasAnyFVar fun f => anteriores.any (·.fvarId! == f)
        let pp := toString (← ppExpr t)
        if depende then
          ps := ps.push (Json.mkObj [("tipo", toJson "parametro"), ("premissa", toJson pp)])
        else
          let cab := (t.getAppFn.constName?).getD Name.anonymous
          let mut provas : Array String := #[]
          for c in idx.getD cab #[] do
            if c == n then continue
            let some cci := env.find? c | continue
            if (← withReducible (isDefEq cci.type t)) then
              let axs ← collectAxioms c
              if axs.all (padraoAxC.contains ·) then
                provas := provas.push c.toString
          -- sem cabeça constante (ex.: implicação ou ∀): procura por enunciado igual (hash)
          if provas.isEmpty then
            for c in idxT.getD t.hash #[] do
              if c == n then continue
              let some cci := env.find? c | continue
              if cci.type == t then
                let axs ← collectAxioms c
                if axs.all (padraoAxC.contains ·) then
                  provas := provas.push c.toString
          ps := ps.push (Json.mkObj [("tipo", toJson "fechada"), ("premissa", toJson pp),
            ("cabeca", toJson cab.toString), ("provas_no_kernel", toJson provas.toList)])
      return ps
    -- provas de classe 1 achadas, e a composição
    let provas : Array Name := prem.foldl (init := #[]) fun acc j =>
      match j.getObjValAs? (List String) "provas_no_kernel" with
      | .ok l => acc ++ (l.toArray.map String.toName)
      | .error _ => acc
    let mut comp : List Json := []
    if !provas.isEmpty then
      let tc ← liftTermElabM <| ATK.ComporIncond.tipoComposto n provas
      if let some t := tc then
        let gerado := ATK.ComporIncond.nomeComposto n
        let mut existentes : Array String := #[]
        for c in idxT.getD t.hash #[] do
          if c == gerado then continue
          let some cci := env.find? c | continue
          if cci.type == t then
            let axs ← collectAxioms c
            if axs.all (padraoAxC.contains ·) then existentes := existentes.push c.toString
        let ppT ← liftTermElabM (do return toString (← ppExpr t))
        let axG ← if env.contains gerado then do
            let a ← collectAxioms gerado; pure (a.map toString).toList
          else pure []
        comp := [Json.mkObj [("enunciado_composto", toJson ppT),
          ("ja_existe_como", toJson existentes.toList),
          ("gerado", toJson gerado.toString), ("gerado_no_build", toJson (env.contains gerado)),
          ("axiomas_gerado", toJson axG)]]
    out := out.push (Json.mkObj [("teorema", toJson s), ("existe", toJson true),
      ("premissas", Json.arr prem), ("composicao", Json.arr comp.toArray)])
  -- modo 2: enunciados do registro (Props sem argumentos) já provados no ambiente?
  let mut props : Array Json := #[]
  if let some srcP := (← IO.getEnv "CLASSES_PROPS") then
    for s in ((← IO.FS.readFile srcP).splitOn "\n").filter (· ≠ "") do
      let n := s.toName
      let some ci := env.find? n | continue
      unless ci.levelParams.isEmpty do continue
      let ehProp ← liftTermElabM (do return (← isProp (mkConst n)))
      unless ehProp do continue
      let alvoT := mkConst n
      let mut provas : Array String := #[]
      for c in idx.getD n #[] do
        let some cci := env.find? c | continue
        if (← liftTermElabM (withReducible (isDefEq cci.type alvoT))) then
          let axs ← collectAxioms c
          if axs.all (padraoAxC.contains ·) then provas := provas.push c.toString
      props := props.push (Json.mkObj [("enunciado", toJson s), ("provas_no_kernel", toJson provas.toList)])
  IO.FS.writeFile dst ((Json.mkObj [("elos", Json.arr out), ("registro", Json.arr props)]).pretty ++ "\n")
  logInfo m!"classificados {out.size}; enunciados do registro {props.size}"

#classificar_hipoteses

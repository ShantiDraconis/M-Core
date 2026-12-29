import ATK.FinalRootSpec
import ATK.TerminalReductionDelta
import ATK.CadeiaCompleta
open Lean Meta Elab Command

partial def visit (env : Environment) (n : Name) (seen : IO.Ref (Std.HashSet Name)) (out : IO.Ref (Array Name)) : IO Unit := do
  if (← seen.get).contains n then return
  seen.modify (·.insert n)
  unless (`ATK).isPrefixOf n do return
  match env.find? n with
  | none => return
  | some ci =>
    let cs := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants) |>.getD #[])
    for c in cs do visit env c seen out
    out.modify (·.push n)

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"

run_cmd do
  let env ← getEnv
  let seen ← IO.mkRef ({} : Std.HashSet Name)
  let out ← IO.mkRef (#[] : Array Name)
  for t in [``ATK.FinalRootSpec.final_root_real_nonempty_iff, ``ATK.FinalRootSpec.alvo_de_final_root_real,
            ``ATK.FinalRootSpec.final_root_nonempty_iff, ``ATK.FinalRootSpec.produtores_iff,
            ``ATK.ClosedMathReal.closedMath_real_of_11, ``ATK.CadeiaCompleta.lacunas_iff] do
    visit env t seen out
  let arr ← out.get
  let mut lines : Array String := #[]
  let mut i := 0
  for n in arr do
    let ci := (env.find? n).get!
    let axs ← Lean.collectAxioms n
    let mods := (env.getModuleIdxFor? n).map (fun idx => env.header.moduleNames[idx.toNat]!.toString) |>.getD "?"
    let ax := String.intercalate "," (axs.toList.map toString)
    lines := lines.push s!"{i}\t{n}\t{kindOf ci}\t{mods}\t{ax}"
    i := i + 1
  IO.FS.writeFile "../registro/oraculo/topo.tsv" (String.intercalate "\n" lines.toList)
  logInfo m!"{arr.size} declarações"

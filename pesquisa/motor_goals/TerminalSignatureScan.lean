import ATK.ExactGlobalFrontierOS
import Lean
open Lean Meta Elab Command
set_option maxHeartbeats 8000000
set_option maxRecDepth 2500
private def dottedName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str Name.anonymous
private def fieldNames := ["rh","beal","ns","pnp","bsdLow","bsdHigh","bsdRefined","hodgeKnown","hodgeMiddle","ymOS"]
run_cmd do
  let file ← IO.FS.readFile "ledger_proof_names.tsv"
  let rows := (file.splitOn "\n").filterMap fun line =>
    match line.splitOn "\t" with | [id, nm] => some (id, dottedName nm) | _ => none
  let env ← getEnv
  let available := rows.filter fun (_, nm) => (env.find? nm).isSome
  logInfo m!"COVERAGE named={rows.length} available={available.length} unavailable={rows.length - available.length}"
  for field in fieldNames do
    liftTermElabM do
      let pname := Name.str `ATK.ExactGlobalFrontierOS.Frontier field
      let info ← getConstInfo pname
      forallBoundedTelescope info.type (some 2) fun _ goal => do
        logInfo m!"FIELD {field}: {goal}"
        for (id, nm) in available do
          try
            let typ ← inferType (← mkConstWithFreshMVarLevels nm)
            if ← withoutModifyingState (withReducible (isDefEq typ goal)) then
              logInfo m!"DIRECT {field} {id} {nm}"
            else
              -- A head match after peeling premises is a candidate, never a discharge.
              for n in [1:5] do
                let matchResult ← withoutModifyingState do
                  let (args, _, body) ← forallMetaTelescopeReducing typ (some n)
                  if args.size < n then return false
                  withReducible (isDefEq body goal)
                if matchResult then
                  logInfo m!"CONDITIONAL {field} {id} {nm} premises={n}"
                  break
          catch _ => logInfo m!"SCAN_ERROR {field} {id} {nm}"

-- Auditoria de axiomas dos 13 módulos compilados sem #print axioms em log (22/12).
-- Lista todo teorema (inclusive privado) de cada módulo e os axiomas de que depende.
-- Padrão aceito: propext, Classical.choice, Quot.sound. Não altera nenhum módulo.
import ATK.BealCrossSieve
import ATK.CertificateCompatibility
import ATK.ConditionalClassification
import ATK.ConvergenceLedger
import ATK.CycleElimination
import ATK.DependencyClosure
import ATK.DependencyRanking
import ATK.FinalRootSystemTerminal
import ATK.GeneratingLaws.Composition
import ATK.ObstrucoesNSYM
import ATK.UnifiedObligations
import ATK.UniversalFormalism
import ATK.UniversalNumericTower

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mods : List Name := [`ATK.BealCrossSieve, `ATK.CertificateCompatibility, `ATK.ConditionalClassification, `ATK.ConvergenceLedger, `ATK.CycleElimination, `ATK.DependencyClosure, `ATK.DependencyRanking, `ATK.FinalRootSystemTerminal, `ATK.GeneratingLaws.Composition, `ATK.ObstrucoesNSYM, `ATK.UnifiedObligations, `ATK.UniversalFormalism, `ATK.UniversalNumericTower]
  let mut total : Nat := 0
  let mut totalBad : Nat := 0
  for modName in mods do
    match env.getModuleIdx? modName with
    | none => IO.println s!"AUDIT_MISSING {modName}"
    | some idx =>
      let names := env.header.moduleData[idx.toNat]!.constNames
      let mut nThm : Nat := 0
      let mut nBad : Nat := 0
      for c in names do
        if c.isInternal && !isPrivateName c then continue
        match env.find? c with
        | some (.thmInfo _) =>
          nThm := nThm + 1
          let axs ← collectAxioms c
          let bad := axs.filter (fun a => !std.contains a)
          if !bad.isEmpty then nBad := nBad + 1
          IO.println s!"AXIOMS {modName} {c} {axs.toList}"
        | _ => pure ()
      total := total + nThm
      totalBad := totalBad + nBad
      IO.println s!"AUDIT_SUMMARY {modName} theorems={nThm} nonstandard={nBad}"
  IO.println s!"AUDIT_TOTAL theorems={total} nonstandard={totalBad}"

import ATK.ExactGlobalFrontierOS
import Lean
open Lean Meta Elab Command
set_option maxHeartbeats 8000000
-- Exact reflected type of MveiTeoria.atestado n in the original source at
-- f79ba250921b1145876ba3dc75459aba95557b4a: 1 ≤ n ∧ n ≤ 417.
-- This checks types, not archaeological claims or terminal proof terms.
run_cmd do
  let fields := ["rh","beal","ns","pnp","bsdLow","bsdHigh","bsdRefined","hodgeKnown","hodgeMiddle","ymOS"]
  liftTermElabM do
    let mut attempts : Nat := 0
    for field in fields do
      let info ← getConstInfo (Name.str `ATK.ExactGlobalFrontierOS.Frontier field)
      forallBoundedTelescope info.type (some 2) fun _ goal => do
        for n in [1:306] do
          let lo ← mkAppM ``LE.le #[mkNatLit 1,mkNatLit n]
          let hi ← mkAppM ``LE.le #[mkNatLit n,mkNatLit 417]
          let sourceType := mkApp2 (mkConst ``And) lo hi
          if ← withoutModifyingState (withReducible (isDefEq sourceType goal)) then
            logInfo m!"DIRECT_MATCH {field} {n}"
      attempts := attempts + 305
    logInfo m!"CHECKED_CATALOG_CANONICAL_TYPES {attempts}; look for DIRECT_MATCH lines"

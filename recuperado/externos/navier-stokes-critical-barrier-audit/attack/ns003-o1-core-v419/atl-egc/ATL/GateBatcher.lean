namespace ATL

inductive ErrorClass where
  | type
  | build
  | axiom
  | semantic
  | openMath
  deriving Repr, DecidableEq, BEq, Inhabited

structure GateError where
  nodeId : String
  errorClass : ErrorClass
  location : String
  detail : String
  depth : Nat
  blocks : List String
  deriving Repr, Inhabited

private def minNat? : List Nat → Option Nat
  | [] => none
  | x :: xs => some (xs.foldl Nat.min x)

def upstreamErrors (xs : List GateError) : List GateError :=
  match minNat? (xs.map (fun e => e.depth)) with
  | none => []
  | some d => xs.filter (fun e => e.depth == d)

structure GateReport where
  gateId : String
  errors : List GateError
  canonical : List GateError
  deriving Repr, Inhabited

def mkGateReport (gateId : String) (errors : List GateError) : GateReport :=
  { gateId := gateId
    errors := errors
    canonical := upstreamErrors errors }

end ATL

import Lake
open Lake DSL
package shantidraconis where

require «m-core» from git
  "https://github.com/ShantiDraconis/Elyon-Public-Proof.git" @ "435b7d44574a904f8b8bf77baed0d74be6970b4d"
@[default_target]
lean_lib ShantiDraconis
@[default_target]
lean_exe shantidraconis where
  root := `Main

@[default_target]
lean_lib Rosetta

@[default_target]
lean_lib RosettaTransport

@[default_target]
lean_lib FinalClosure

@[default_target]
lean_lib ExactTruncation

@[default_target]
lean_lib NumericTransport

@[default_target]
lean_lib ContextualEquality

@[default_target]
lean_lib ExpandedEquality

@[default_target]
lean_lib ExtendedLogic

@[default_target]
lean_lib LogicExpressions

@[default_target]
lean_lib OrionUCIF

@[default_target]
lean_lib RootVector

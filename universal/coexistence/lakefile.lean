import Lake
open Lake DSL
package coexistence where
@[default_target]
lean_lib Coexistence where
  roots := #[`Coexistence, `Interface_ExactTruncation, `Interface_NumericTransport, `Interface_ContextualEquality, `Interface_ExpandedEquality, `Interface_ExtendedLogic, `Interface_LogicExpressions, `Interface_Rosetta, `Interface_RosettaTransport, `Interface_FinalClosure, `Interface_OrionUCIF, `Interface_RootVector, `Interface_ShantiDraconis]

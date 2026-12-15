import Lake
open Lake DSL

package «m-core» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.19.0"

@[default_target]
lean_lib MCore where
  srcDir := "lean"

lean_lib PiResearch where
  srcDir := "external/pi/formal"
  roots := #[`TailProducers, `RuptureClosureWitnesses, `ReconvergenceBridge, `PiSymmetry, `UniversalRuptureTensor, `DiscreteRepresentationRecovery, `AffineTemporalDynamics, `UnifiedResidualDynamics, `PositionalTranslationDynamics, `UniversalInvariantWitnesses, `TruncationPrimeOperators, `DifferentialReconvergence, `PiScale, `PiScaleBounds, `PiEnergyDyad, `PiHaarReconvergence, `PiRunningEnvelope, `PiFibonacciTransport, `UniversalTailControls, `TailExactWitnesses, `PiExistingAudit]

lean_lib PiPrefixAudit where
  srcDir := "external/pi/formal"
  roots := #[`PiPrefixCertificate]

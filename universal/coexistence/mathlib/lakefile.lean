import Lake
open Lake DSL
package coexistenceHistorical where
require coexistence from ".."
require «m-core» from git
  "https://github.com/ShantiDraconis/Elyon-Public-Proof.git" @ "435b7d44574a904f8b8bf77baed0d74be6970b4d"
@[default_target]
lean_lib HistoricalIntegrated where
  roots := #[`HistoricalIntegrated, `ShantiDraconis]

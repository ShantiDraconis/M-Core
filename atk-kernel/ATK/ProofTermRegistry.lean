import ATK.FinalRootSystemTerminal
import ATK.DeclarationRegistry
namespace ATK.ProofTermRegistry
structure Entry where
  declaration : ATK.DeclarationRegistry.Declaration
  proof : declaration.statement
end ATK.ProofTermRegistry

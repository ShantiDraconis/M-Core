import ATK.FinalRootSystemTerminal
namespace ATK.TransitiveDependencyGraph
inductive Reach {α : Type} (edge : α → α → Prop) : α → α → Prop where
  | step {a b} : edge a b → Reach edge a b
  | trans {a b c} : Reach edge a b → Reach edge b c → Reach edge a c
end ATK.TransitiveDependencyGraph

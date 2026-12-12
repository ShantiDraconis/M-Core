import ATK.FinalRootSystemTerminal
namespace ATK.ConditionalClassification
theorem applyConditional {P Q : Prop} (h : P → Q) (p : P) : Q := h p
end ATK.ConditionalClassification

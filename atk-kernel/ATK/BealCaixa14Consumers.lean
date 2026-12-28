import ATK.BealCaixa14
namespace ATK.BealCaixa14
open ATK.UnifiedObligations
/-- Every smaller box is now supplied by the newly certified B=14 checker. -/
theorem caixas_ate14 (B : ℕ) (hB : B ≤ 14) : bealCaixa B :=
  bealCaixa_anti hB caixa14
#print axioms caixas_ate14
end ATK.BealCaixa14

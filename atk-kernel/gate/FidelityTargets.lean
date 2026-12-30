import ATK.YMFidelidade

/-!
# Fidelity targets: L5 (Yang–Mills)

Compilation fails if a statement below differs from what the criterion claims.
-/

example {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} :
    ATK.YMFidelidade.FielL5 Y ↔ (ATK.Conditional.YangMills.ClayYMQ Y ↔ ATK.YMOficial.YMNucleo) :=
  Iff.rfl

example : ATK.YMFidelidade.FielL5 ATK.F1YM.modeloVacuo ↔ ATK.YMOficial.YMNucleo :=
  ATK.YMFidelidade.fiel_vacuo_iff

#print axioms ATK.YMFidelidade.nucleo_de_fiel
#print axioms ATK.YMFidelidade.fiel_vacuo_iff

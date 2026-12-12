import ATK.GeneratingLaws.ResidualWitnesses
import ATK.F1YM

/-!
# Fidelity audit of the ten witness books

`ATK.GeneratingLaws.ResidualWitnesses H Y` leaves `H : L3` and `Y : L5` free. With the vacuous
Yang–Mills model the two YM books hold trivially, so W09 (`LRQ`) and W10 (`LELE`) have no fixed
statement until a faithful `L5` is constructed with a fidelity theorem (as `L1_fiel` does for NS).
The same check is owed for `L3` (W04 `LRAC`, W05 `LDAR`).
-/

example : ATK.GeneratingLaws.LRQ ATK.F1YM.modeloVacuo ∧ ATK.GeneratingLaws.LELE ATK.F1YM.modeloVacuo :=
  ⟨ATK.F1YM.vale_no_vacuo.2.1, ATK.F1YM.vale_no_vacuo.1⟩

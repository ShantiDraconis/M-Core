import ATK.MudancaVariaveisBase
import ATK.MordellWeilGeral

/-! O lema de transporte genérico fica no módulo base; a finitude de índice
da curva normalizada é fornecida pelo teorema independente de descida. -/

open WeierstrassCurve WeierstrassCurve.Affine

namespace ATK.MudancaVariaveis

/-- Finitude de E(ℚ)/2E(ℚ), preenchendo o parâmetro original com a prova de descida. -/
theorem fraco_de_normal (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.FiniteIndex :=
  fraco_de_normal_of W (ATK.MordellWeilGeral.fraco_a1a3 (normal W) rfl rfl)

end ATK.MudancaVariaveis

#print axioms ATK.MudancaVariaveis.fraco_de_normal

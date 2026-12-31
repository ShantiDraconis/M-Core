import ATK.MatrizE.ETransport
import ATK.RHCadeiaJanelas20261231
/-! # Matriz E · composição infinita com passagem provada

Rota infinita só conta com a passagem demonstrada: `rhate_sequencia` compõe infinitas janelas adjacentes
`(t n, t (n+1)]` a partir de `RHateSup (t 0)` e dá `RHateSup (t n)` para todo `n` (indução, não convergência
presumida). Com `t n → ∞` isso seria RH inteira — esse limite não é provado aqui.
-/
namespace ATK.MatrizE
open ATK.RHJanelas

theorem rhate_sequencia (t : ℕ → ℝ) (h0 : RHateSup (t 0)) (hw : ∀ n, NaReta (t n) (t (n + 1))) :
    ∀ n, RHateSup (t n)
  | 0 => h0
  | n + 1 => rhate_estende (rhate_sequencia t h0 hw n) (hw n)

#print axioms rhate_sequencia
end ATK.MatrizE

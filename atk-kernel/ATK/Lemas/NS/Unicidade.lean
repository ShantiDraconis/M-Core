import ATK.NSUnico

/-!
# NS-D1 · Juízo de domínio de NS-L6: a enstrofia do modelo não cai no valor-lixo do `sSup`

1. **Proposição.** se `U` é solução local (`SolucaoLocal ν u₀ T U P`), `t ∈ [0, T)` e `U` é limitada em `ℝ³ × [0, t]`, então a enstrofia do modelo genuíno em `t` é exatamente `∫ |∇U(·, t)|²`: o conjunto cujo `sSup` define `modeloNS.enstrophy` é o singleton desse valor.
2. **Enunciado Lean (molde).** `modeloNS.enstrophy (ν, u₀) t = ∫ x, gradSq (fatia U t) x` (abaixo).
3. **Parâmetros.** ν > 0; u₀ : E3 → E3; T; U : E3 × ℝ → E3; P : E3 × ℝ → ℝ; t ∈ [0, T); B com ‖U(x, s)‖ ≤ B em [0, t].
4. **Margem.** igualdade exata.
5. **Alcance.** `ATK.LigacaoNS.modeloNS`; vale para toda solução local limitada, não só para a construída em `NSCriterio.criterio`.
6. **Evidência.** `ATK.NSUnico.unicidade` (fraca-forte) e `csSup_singleton`; é o `have hens` de `NSCriterio.criterio`, agora como lema exportado.
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** NSUnico.
10. **Prova Lean.** `ATK.Lemas.NS.enstrophy_eq_of_bdd`.
11. **Ligação com o produtor.** fecha a pendência de domínio de NS-L6: com uma solução local limitada, o `sSup` que define a enstrofia não é vazio nem ilimitado, então o valor convencional 0 não aparece.
-/

set_option autoImplicit false

open MeasureTheory Set
open ATK.LigacaoNS (E3 gradSq fatia SolucaoLocal)

namespace ATK.Lemas.NS

theorem enstrophy_eq_of_bdd {ν : ℝ} (hν : 0 < ν) {u₀ : E3 → E3} {T : ℝ}
    {U : E3 × ℝ → E3} {P : E3 × ℝ → ℝ} (hS : SolucaoLocal ν u₀ T U P)
    {t : ℝ} (ht : t ∈ Ico 0 T) {B : ℝ} (hB : ∀ x, ∀ s ∈ Icc 0 t, ‖U (x, s)‖ ≤ B) :
    ATK.LigacaoNS.modeloNS.enstrophy (ν, u₀) t = ∫ x, gradSq (fatia U t) x := by
  show sSup {E | ∃ T' U' P', t < T' ∧ SolucaoLocal ν u₀ T' U' P' ∧
    E = ∫ x, gradSq (fatia U' t) x} = _
  have e : {E | ∃ T' U' P', t < T' ∧ SolucaoLocal ν u₀ T' U' P' ∧
      E = ∫ x, gradSq (fatia U' t) x} = {∫ x, gradSq (fatia U t) x} := by
    ext E
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨T', U', P', hT', hU', rfl⟩
      have hu := ATK.NSUnico.unicidade hU' hS hν ht.1 hT' ht.2 hB
      have ef : fatia U' t = fatia U t := funext fun x => hu x t ⟨ht.1, le_rfl⟩
      rw [ef]
    · rintro rfl
      exact ⟨T, U, P, ht.2, hS, rfl⟩
  rw [e, csSup_singleton]

end ATK.Lemas.NS

#print axioms ATK.Lemas.NS.enstrophy_eq_of_bdd

import ATK.NSContinua

/-!
# NS-L2 · Evolução da enstrofia

1. **Proposição.** d/dt Q 1 ≤ −(c/2)·Q 2 + K₁(c, A, E) quando Q 1 ≤ E e Q 0 ≤ A (forma absorvida); forma com μ > 0 livre em `enstrofia_deriv_le`.
2. **Enunciado Lean (molde).** os tipos de `ATK.NSContinua.enstrofia_deriv_le` e `ATK.NSContinua.enstrofia_deriv_abs` (já existentes).
3. **Parâmetros.** c, T, v com SolF c T v; t ∈ [0,T]; μ > 0 (forma livre); E ≥ 0 e A (forma absorvida).
4. **Margem.** exata, com constante explícita K₁ c A E.
5. **Alcance.** classe SolF; a cota depende de E, isto é, de um limite já suposto para Q 1.
6. **Evidência.** `ATK.NSContinua.enstrofia_deriv_le`, `ATK.NSContinua.enstrofia_deriv_abs`.
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** NS-L3 (interpolação), NSRegular.
10. **Prova Lean.** `ATK.NSContinua.enstrofia_deriv_le`, `ATK.NSContinua.enstrofia_deriv_abs`.
11. **Ligação com o produtor.** leva à desigualdade cúbica y′ ≤ −a·y + b·y³ para y = Q 1.
-/

set_option autoImplicit false

#check @ATK.NSContinua.enstrofia_deriv_le
#print axioms ATK.NSContinua.enstrofia_deriv_le
#check @ATK.NSContinua.enstrofia_deriv_abs
#print axioms ATK.NSContinua.enstrofia_deriv_abs

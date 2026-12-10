import ATK.NSContinua

/-!
# NS-L1 · Lema de energia

1. **Proposição.** na classe de Fourier SolF, a energia não cresce: Q 0 (v(·,t)) ≤ Q 0 (v(·,0)) em [0,T].
2. **Enunciado Lean (molde).** o tipo de `ATK.NSContinua.energia_decresce` (já existente; ver `#check`).
3. **Parâmetros.** c > 0 (viscosidade no lado de Fourier, c = 4π²ν), T > 0, v : E3 × ℝ → C3 com SolF c T v, t ∈ [0,T].
4. **Margem.** exata (desigualdade).
5. **Alcance.** soluções na classe SolF (suaves, pesos polinomiais, divergência nula, hermitianas) em intervalo fechado.
6. **Evidência.** `ATK.NSContinua.energia_decresce`.
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** NSEquacao, NSRegular.
10. **Prova Lean.** `ATK.NSContinua.energia_decresce`.
11. **Ligação com o produtor.** dá ∫ y ≤ E₀/(2ν): a única informação global disponível. Não controla sup y.
-/

set_option autoImplicit false

#check @ATK.NSContinua.energia_decresce
#print axioms ATK.NSContinua.energia_decresce

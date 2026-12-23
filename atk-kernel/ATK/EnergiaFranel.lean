import ATK.EnergiaFranel.Cauda

/-!
# `ATK.EnergiaFranel` — energia periódica exata e cauda certificada do resíduo de Möbius corrigido

Módulos (só Mathlib; nenhuma hipótese, nenhum axioma de projeto):

* `ATK.EnergiaFranel.Franel`: identidade de Franel `Σ_{r<ab} s_a(r)s_b(r) = ab(mdc(a,b)² − 1)/12`.
* `ATK.EnergiaFranel.Jordan`: `Σ_{d∣n} J₂(d) = n²`, `4J₂(n) ≥ n²`, energia periódica
  `Σ_{r<L} B(r)² = L(B̄² + V)`, `V` pela convolução de Jordan e `V_N ≥ (1/48)#{N/2<d<N livre de quadrados}`.
* `ATK.EnergiaFranel.Cauda`: `B_N = Bf(c^M)`, discrepância `|Σ_{janela}(B² − 𝒬)| ≤ C_N` e cauda exata
  `|Σ_{X≤m<X+H} B²/(m(m+1)) − 𝒬(1/X − 1/(X+H))| ≤ C_N/(X(X+1))` uniforme em `H`; truncamento `≤ K²/X`.

O que isto **não** faz: não prova `W_N → 0` (para esta família `W_N ∈ [0,032; 0,039]` em `N = 10…3000`,
ver `docs/convergencia-unificada/ROTA_NAO_SUAVIZADA.md`), não prova `D_N → 0` nem RH.
`FINAL_ROOT` continua `NOT_VERIFIED`.
-/

#print axioms ATK.EnergiaFranel.franel
#print axioms ATK.EnergiaFranel.soma_serra_quad
#print axioms ATK.EnergiaFranel.soma_mod_progressao
#print axioms ATK.EnergiaFranel.soma_J2
#print axioms ATK.EnergiaFranel.J2_ge
#print axioms ATK.EnergiaFranel.mdc_sq_sub_one
#print axioms ATK.EnergiaFranel.soma_produto_multiplo
#print axioms ATK.EnergiaFranel.energia_periodica
#print axioms ATK.EnergiaFranel.variancia_jordan
#print axioms ATK.EnergiaFranel.variancia_moebius_ge
#print axioms ATK.EnergiaFranel.B_eq_Bf
#print axioms ATK.EnergiaFranel.janela_periodica
#print axioms ATK.EnergiaFranel.discrepancia
#print axioms ATK.EnergiaFranel.cauda_exata
#print axioms ATK.EnergiaFranel.truncamento

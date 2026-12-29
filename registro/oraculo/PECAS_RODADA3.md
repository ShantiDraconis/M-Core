# Oráculo, rodada 3: peças menores (29/12/2026)

Termos novos no kernel (`ATK/Oraculo/Pecas20261229.lean`, Lean 4.34, só axiomas padrão). Nenhuma folha fecha. Delta: 0.

## RH em altura limitada

- `zAte_regiao`: para todo `T ≥ 0`, nenhum zero com `Re s ≥ 1 − 1/(256·A T)` e `|Im s| ≤ T`.
- Em `T = 14` isso é `1 − 4.86e-12`: a faixa coberta é minúscula.
- Cadeia: `faixa_estreitada` → `A_mono` → `zAte_regiao` → `ResiduoRHAltura` → `rh_iff_residuo_altura`.

## Beal com bases limitadas

- `PecaBealAte 20 x y z` para os 25 triplos residuais com `3 ≤ x ≤ y ≤ 6`, por reflexão (`chkT_correto`, `decide +kernel`), mais os simétricos.
- Cadeia: `residual_x_y_z` → `beal_ate20_x_y_z` → `pecaBeal_iff` → `beal_iff_pecasAte` → `beal_iff_residuo`.

## Táticas mais fortes, duas rodadas

`positivity | linarith | nlinarith | gcongr | field_simp | norm_num | simp | omega | aesop` nas 11 peças, antes e depois de desdobrar: 0 fechadas. O goal exato onde cada uma para está em `PECAS_RODADA3.json` e nos logs de `rodada3/`. `polyrith` não roda aqui (precisa do Sage pela rede).

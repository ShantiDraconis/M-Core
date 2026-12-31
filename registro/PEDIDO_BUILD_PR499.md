# Pedido de build no pino (PR #499)

O GitHub Actions da conta está travado por cobrança ("account is locked due to a billing issue"), e a
sessão que abriu este PR não tem cache da Mathlib. Quem já compila no pino Lean 4.35 / Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` (PRs #502 e #507) pode rodar, na raiz `atk-kernel/`:

```bash
lake build ATK.Oraculo.Fidelidade20261230 ATK.Oraculo.GateFidelidade20261230 \
  ATK.Oraculo.Universos20261230 ATK.Oraculo.NavierStokesAlvos20261230 \
  ATK.Oraculo.NavierStokesHeranca20261230 ATK.LEGI.HierarquiaTipada20261230
for f in ATK/Oraculo/Fidelidade20261230 ATK/Oraculo/GateFidelidade20261230 ATK/Oraculo/Universos20261230 \
         ATK/Oraculo/NavierStokesAlvos20261230 ATK/Oraculo/NavierStokesHeranca20261230 ATK/LEGI/HierarquiaTipada20261230; do
  lake env lean "$f.lean"          # imprime os #print axioms
done
lake env leanchecker ATK.Oraculo.GateFidelidade20261230 ATK.Oraculo.Universos20261230
```

`ATK.Oraculo.HerancaFolhas20261230` pede a GRH (`lake build ATKExterno`, ~24 GB).

Esperado: só `propext`, `Classical.choice`, `Quot.sound` (e nenhum axioma em `lawvere`). Se algo não
compilar, os pontos de risco são os lemas de ℝ da Mathlib em `GateFidelidade20261230`
(`le_trans`, `zero_lt_one`, `norm_num`, `not_le`): a réplica sem Mathlib usou ℤ. Registrar o
resultado em `registro/KERNEL_DELTA.json` e neste PR.

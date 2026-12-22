# Certificado ATK v1 — ShantiDraconis/m-core-hodge

- Commit verificado: `007d0e437fd980319db7c5d8d56b98eb9b97c552` (tag `atk-kernel-cert-v1`)
- Gerado em: 2026-10-11T23:51:55+00:00
- Teoremas aceitos pelo kernel: **2/2**

## ATK kernel check
- Execução: https://github.com/ShantiDraconis/m-core-hodge/actions/runs/38181952312
- Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
- SHA-256 das fontes: `3180e1af26a437dabdafab8f80705fd1c29e32c388f39149988358a5a9bcdfc6`
- Job “Lean 4 + Mathlib — compilação e auditoria de axiomas”: success

| Teorema | Veredito | Axiomas |
|---|---|---|
| `ATK.Hodge.linear_realization` | ✅ CERTIFIED  | propext, Classical.choice, Quot.sound |
| `ATK.Hodge.realization_unique` | ✅ CERTIFIED  | propext, Classical.choice, Quot.sound |

Lemas auxiliares e cálculos concretos. Nenhuma das sete conjecturas foi provada; OPEN_MATH=true.

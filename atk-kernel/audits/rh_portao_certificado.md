# Certificado do portão RH (M-Core)

Emitido em 2026-12-09T13:40:30+00:00 por compilação real nesta máquina; nada aqui foi digitado à mão.

- Lean: `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Prova externa: `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (módulo `Main`, `riemannHypothesis : RiemannHypothesis`)
- Base: `lemas/produtores-rh-ns@1fea7f585f`
- Compilação: Build completed successfully (9898 jobs); 0 erros; clones rasos por git no commit exato do lake-manifest; cache da Mathlib inacessível pelo proxy, Mathlib compilada do código-fonte.
- Máquina: 2 CPUs.

## Axiomas reportados pelo kernel

- `ATK.Lemas.RH.cotaResidual_externa`: propext, Classical.choice, Quot.sound
- `ATK.Terminal.RH.produtor`: propext, Classical.choice, Quot.sound
- `ATK.Terminal.RH.terminal`: propext, Classical.choice, Quot.sound

## Instalador e auditor (execução local)

- `instalar_portao.py RH`: INSTALADO — ATK.Terminal.RH.terminal : _root_.RiemannHypothesis (axiomas [propext, Classical.choice, Quot.sound])
- `universal_green.py`: `LINES_GREEN = 1/7`, `RESOLVED = 1/7`, `UNIVERSAL_GREEN = False`, `FINAL_ROOT = None`, `BRIDGES_IN_KERNEL = 3/6`.
- Linha Riemann: ✅ PROVADA (portão presente, compilado, enunciado literal, axiomas padrão, tipo = `_root_.RiemannHypothesis`).

## SHA-256

- `ATK/Terminal/RH.lean`: `1c9e9ba2da7361761f07f2e3eec6174e4cb1d0e754e829b6277067864cf993e2`
- `ATK/Lemas/RH/CotaResidualExterna.lean`: `505453687d79a512bcc8f1d6de38adfc68e83e00a8d020556d7af8cfc05dfa45`
- `ATK/Lemas/RH/Reciproca.lean`: `7cb4d523a791c72e62b9f5898427a1b2e93ba17a47ff158a1fda82b42fffb7c5`
- `ATK.lean`: `e775d24299476029f4079a7bf537683d759da27b6aa43b2351f5f350ea63eedf`
- `scripts/expected_theorems.txt`: `ad6e6565934339d506269c24c2c1d02ca360fa8f331ca87e03a4c22332fc5311`
- `lean-toolchain`: `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c`
- `lakefile.toml`: `c353042a943403e217b3b8ef935b38f6a95176c903f56eb3b23ac0bad14967af`
- `lake-manifest.json`: `e483ded8f615ab603fef064576301a4db0aeaec822e0bc7b55cf861cbb712bab`

## Não feito

- HerancaRH: não compilado (depende de ATK.DeltaCertificado, certificado numérico que passa de 8 min por arquivo)
- CI oficial: GitHub Actions bloqueado (startup_failure); o cálculo acima é local, com os mesmos scripts
- obligations.json: status de O1m continua OPEN_MATH (campo digitado; não alterado por regra do projeto)

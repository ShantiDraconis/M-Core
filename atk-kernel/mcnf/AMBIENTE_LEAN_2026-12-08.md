# Tentativa de rodar Lean nesta sessão (2026-12-08)

- Lean 4.34.1 (toolchain do projeto) instalado a partir do release do GitHub, descompactado via Node (sem `zstd`): `lean --version` e `lake --version` funcionam.
- `lake exe cache get`: 0 de 8908 arquivos baixados; o host do cache do Mathlib respondeu 403 (política de rede da sessão). Sem cache, o Mathlib só compila do código-fonte.
- Máquina da sessão: 2 núcleos, 7 GB de RAM: compilar o Mathlib inteiro não é viável aqui.
- Sonda: `lake build Mathlib.Data.Finset.Card` compilou 618 módulos com sucesso (~13 min, 2 núcleos). Depois `Mathlib.Data.Fintype.Card` e `Mathlib.Tactic.DeriveFintype`.
- Resultado real: `MCoreFalta.lean` parte A (Obl, Falta, peso, união) compila e `#print axioms` dá só propext, Classical.choice, Quot.sound. Erro achado e corrigido: `deriving Fintype` falhou com imports mínimos; troquei por instância explícita. A parte B (ℝ: rpow, log, sqrt) e os demais rascunhos ainda NÃO foram compilados (exigem Analysis/Topology do Mathlib, milhares de módulos).
- CI do GitHub: execuções recentes terminam em `startup_failure` sem jobs (provável limite de gasto de Actions).
Nada foi compilado do ATK; o estado das linhas não mudou.

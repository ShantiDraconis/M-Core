# Certificação no Railway — plano (não executado)

* Projeto: "Shanti Draconis - M-Core", ambiente `research`.
* Serviço existente: `atk-kernel-gate` (Dockerfile `atk-kernel/gate/Dockerfile`, 8 vCPU, 24 GB,
  `restartPolicy NEVER`). Hoje aponta para `main` em 976198e.
* O que rodaria: um deploy com `GATE_MODE=unified` e `TARGET_SHA=<commit desta PR>` (fonte: esta
  branch ou a `main` após o merge). O modo baixa o cache oficial da Mathlib (o Railway alcança o
  servidor do cache), compila só os 7 módulos novos e o que eles importam (inclui `import Mathlib`
  via `ConflictResolution`), audita os `#print axioms` com `gate/check_gate.py` e imprime o mapa
  cruzado.
* Custo estimado: ≈ US$ 0,55 por hora no limite de 8 vCPU/24 GB (cobrança por uso real; o
  `atk-kernel-gate` já roda assim). Estimativa de 30–90 min ⇒ ≈ US$ 0,30–0,85.
* Precisa do sim do titular antes de: mudar a branch do serviço ou as variáveis, e disparar o
  deploy.

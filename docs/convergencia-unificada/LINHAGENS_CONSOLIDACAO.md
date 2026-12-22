# Linhagens trazidas pela consolidação (#258) — 22/12/2026

A consolidação copiou para o main módulos de branches cujas dependências no main têm outra versão.

- **NS (branch `atk/rh-rho-independent`)**: 26 módulos separados em `ATK/NSR/` com namespace `ATK.NSR.*`; compilam (`lake build` ok). As versões do main (`NSEnergia`, `NSMild`, …) ficam como estão para os módulos do main.
- **Cook–Levin (branch `atk/cook-levin-janela-20261014`)**: `CookLevinInicio`, `CookLevinRestricao`, `CookLevinMolde` e os que os importam (`CookLevinVerificador`, `CookLevinPrograma`, `CookLevinFinal`) dependem de versões de `CookLevinTableau`, `CookLevinReducao`, `Conditional`, `FinalRoot`, `Termos` e outros 33 módulos diferentes das do main. Saíram do `ATKExtra`; continuam compilando na própria branch. Separar essa linhagem mexe em `Conditional` e `FinalRoot`: pendente.
- **SD001CompleteAudit** redeclara `SD001Geometry`/`SD001SphereTorus`: fora do `ATKExtra`, compilado como alvo próprio.

# Relatório do agente MCNF

Auditor determinístico; não prova nada. `lake` disponível: **False**.

| Linha | declaração | falta | exigências ≠ 2 |
|---|---|---|---|
| RH | Unresolved | 17 | semHipoteses, quantificadores, dominio, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, auditorRecalculou |
| Beal | Unresolved | 19 | semHipoteses, quantificadores, dominio, dependenciasProvadas, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, auditorRecalculou |
| NS | Unresolved | 17 | semHipoteses, quantificadores, dominio, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, auditorRecalculou |
| PNP | Unresolved | 17 | semHipoteses, quantificadores, dominio, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, auditorRecalculou |
| Hodge | Unresolved | 23 | semHipoteses, quantificadores, dominio, dependenciasProvadas, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, ligacaoFechada, fidelidadeSemantica, auditorRecalculou |
| BSD | Unresolved | 23 | semHipoteses, quantificadores, dominio, dependenciasProvadas, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, ligacaoFechada, fidelidadeSemantica, auditorRecalculou |
| YM | Unresolved | 23 | semHipoteses, quantificadores, dominio, dependenciasProvadas, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, ligacaoFechada, fidelidadeSemantica, auditorRecalculou |

UNIVERSAL_GREEN = **False** · CLOSED_MATH = **False** · FINAL_ROOT = **None**
Ciclo no grafo de imports de ATK: None

## Certificados de ligação/fidelidade no TSV

- RH: `ATK.NecessidadeRH.rh_iff_DN` → OK ['Classical.choice', 'Quot.sound', 'propext']
- Beal: `ATK.BealCompleto.beal_teorema_completo` → OK ['Classical.choice', 'Quot.sound', 'propext']
- NS: `ATK.LigacaoNS.clayA_iff` → OK ['Classical.choice', 'Quot.sound', 'propext']
- PNP: `ATK.ModeloPNP.fiel` → OK ['Classical.choice', 'Quot.sound', 'propext']
- PNP: `ATK.ModeloPNP.fielL2` → OK ['Classical.choice', 'Quot.sound', 'propext']
- BSD: `ATK.BSDPortoes.clay_fiel` → OK ['Classical.choice', 'Quot.sound', 'propext']
- BSD: `ATK.BSDPortoes.full_iff` → OK []

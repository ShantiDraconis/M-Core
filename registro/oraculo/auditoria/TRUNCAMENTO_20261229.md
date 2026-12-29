# Auditoria de truncamentos nas 11 folhas (29/12/2026)

Delta: 0. Nada foi reestruturado, porque não há truncamento sem cota no fecho das folhas.

- **Enunciados (pino 4.35):** 9.426 constantes no fecho das 11 folhas, 0 truncamentos. As folhas falam dos objetos exatos.
- **Módulos:** 48 módulos (11.407 linhas) no fecho de imports, sem Float nem native_decide e sem decimal em código. O único valor com N fixo é `cert_Dinf_numerico` (D_256 ≤ 0,00823372), que entra só como hipótese explícita.
- **Só numérico (c):** 29 JSON, 10 Python/mjs e 9 LaTeX com valores decimais; ficam como VERIFICATION_REQUIRED e não alimentam fechamento.

Script: `atk-kernel/mcnf/AuditoriaTruncamento.lean`. Fecho por folha: `fecho_enunciados_pino435.tsv`.

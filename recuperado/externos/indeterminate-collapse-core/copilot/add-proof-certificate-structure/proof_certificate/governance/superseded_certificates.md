# Certificados Supersedidos

## Propósito

Este documento mantém registro de todas as versões anteriores do certificado 
que foram supersedidas por versões mais recentes.

---

## Status Atual

**Certificado Atual:** v1.0.0  
**Data:** 2026-02-04  
**Status:** ATIVO (primeira versão)

---

## Certificados Supersedidos

### Status

**Número de Certificados Supersedidos:** 0  
**Razão:** Esta é a primeira versão do certificado

---

## Como Ler Este Documento

Quando versões futuras forem emitidas, este documento será estruturado assim:

### Versão X.Y.Z (SUPERSEDIDA)

**Data de Emissão:** YYYY-MM-DD  
**Data de Supersedência:** YYYY-MM-DD  
**Supersedida por:** vA.B.C  
**Razão da Supersedência:** [Explicação]

**Status:** SUPERSEDIDA (mas ainda válida) / REVOGADA (inválida)

**O que mudou:**
- Lista de mudanças principais
- Melhorias introduzidas
- Problemas corrigidos

**Acesso à versão antiga:**
- Tag Git: `vX.Y.Z`
- Comando: `git checkout vX.Y.Z`
- Release: [Link para GitHub Release]

**Recomendação:** Usar versão mais recente (vA.B.C)

---

## Política de Manutenção

### Versões Supersedidas

**Mantidas no repositório:** ✅ Sim, via tags Git  
**Acessíveis publicamente:** ✅ Sim, sempre  
**Documentadas:** ✅ Completamente neste arquivo

### Por Que Manter Versões Antigas

1. **Rastreabilidade**
   - Histórico completo do projeto
   - Auditoria e transparência

2. **Reprodutibilidade**
   - Permite replicar trabalhos baseados em versões antigas
   - Importante para citações

3. **Comparação**
   - Ver evolução do trabalho
   - Entender mudanças

4. **Integridade**
   - Não ocultar histórico
   - Manter honestidade científica

---

## Distinção: Supersedido vs Revogado

### SUPERSEDIDO

**Status:** Ultrapassado mas ainda válido  
**Uso:** Nova versão recomendada, antiga aceitável  
**Acesso:** Completamente acessível  
**Citação:** Pode ser citado com nota de versão

**Exemplo:** v1.0.0 supersedido por v1.1.0 (melhorias)

### REVOGADO

**Status:** Inválido, não deve ser usado  
**Uso:** Apenas nova versão é válida  
**Acesso:** Acessível com aviso de revogação  
**Citação:** Não deve ser citado

**Exemplo:** v1.0.0 revogado por erro fundamental

---

## Migrando de Versões Antigas

### Guia Geral de Migração

Quando uma nova versão MAJOR for lançada:

1. **Ler Changelog**
   - Verificar mudanças principais
   - Identificar breaking changes

2. **Avaliar Impacto**
   - Como mudanças afetam seu uso
   - Necessidade de atualização

3. **Atualizar Referências**
   - Citar nova versão
   - Atualizar links e referências

4. **Testar Compatibilidade**
   - Verificar que mudanças não quebram uso

### Guias Específicos

[Guias específicos serão adicionados quando versões futuras forem lançadas]

---

## Comparação de Versões

### Tabela de Versões

| Versão | Data | Status | Principais Características |
|--------|------|--------|---------------------------|
| 1.0.0  | 2026-02-04 | ATIVO | Lançamento inicial, 9 níveis |

[Mais versões serão adicionadas conforme lançadas]

---

## Compatibilidade Entre Versões

### Matriz de Compatibilidade

[A ser preenchida quando houver múltiplas versões]

**Exemplo futuro:**
```
v2.0.0 <- Não compatível <- v1.x.x
v1.2.0 <- Compatível <- v1.1.0
v1.1.0 <- Compatível <- v1.0.0
```

---

## Histórico de Supersedências

### Linha do Tempo

```
2026-02-04: v1.0.0 lançado (atual)
[Futuras supersedências serão registradas aqui]
```

---

## Citando Versões Antigas

### Como Citar

**Versão Atual:**
```
Draconis (2026). Indeterminate Collapse Core v1.0.0. 
Certificate ICC-CERT-2026-001.
GitHub: ShantiDraconis/indeterminate-collapse-core
```

**Versão Antiga (quando aplicável):**
```
Draconis (YYYY). Indeterminate Collapse Core vX.Y.Z [SUPERSEDED].
Certificate ICC-CERT-YYYY-XXX.
Superseded by v1.0.0 on YYYY-MM-DD.
GitHub: ShantiDraconis/indeterminate-collapse-core/tree/vX.Y.Z
```

---

## Acesso Técnico a Versões Antigas

### Via Git

```bash
# Listar todas as versões
git tag -l

# Acessar versão específica
git checkout v1.0.0

# Ver diferenças entre versões
git diff v1.0.0 v2.0.0

# Ver histórico de um arquivo
git log --follow proof_certificate/CERTIFICATE.md
```

### Via GitHub

1. Ir para [Releases](https://github.com/ShantiDraconis/indeterminate-collapse-core/releases)
2. Selecionar versão desejada
3. Baixar source code ou assets

---

## Responsabilidade de Manutenção

**O autor compromete-se a:**

- ✅ Manter todas as versões acessíveis via Git
- ✅ Documentar supersedências claramente
- ✅ Fornecer guias de migração
- ✅ Explicar razões para mudanças
- ✅ Nunca deletar histórico

---

## Arquivo Histórico

### Propósito

Este documento serve como arquivo histórico permanente de todas as versões 
do certificado, garantindo:

1. Rastreabilidade completa
2. Reprodutibilidade científica
3. Transparência total
4. Integridade do trabalho

---

## Declaração

**Todas as versões do certificado, supersedidas ou não, serão mantidas 
acessíveis permanentemente através do repositório Git, com documentação 
completa de mudanças e razões para supersedência.**

**Histórico não será apagado ou ocultado, mantendo compromisso com 
transparência e integridade científica.**

---

**Última Atualização:** 2026-02-04  
**Versão Atual do Certificado:** 1.0.0  
**Certificados Supersedidos:** 0  
**Próxima Revisão:** Quando nova versão for lançada

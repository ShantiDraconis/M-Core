# Data e Versionamento

## Versão do Certificado

**Versão Atual:** 1.0.0  
**Data de Emissão:** 2026-02-04  
**Status:** ATIVO

## Controle de Versão Semântico

Este projeto segue o [Semantic Versioning 2.0.0](https://semver.org/):

- **MAJOR.MINOR.PATCH**
- **MAJOR:** Mudanças incompatíveis ou reestruturação fundamental
- **MINOR:** Adições de funcionalidade compatíveis com versões anteriores
- **PATCH:** Correções de bugs compatíveis com versões anteriores

## Histórico de Versões

### v1.0.0 (2026-02-04)
- ✅ Emissão inicial do certificado
- ✅ Estrutura completa de 9 níveis implementada
- ✅ Documentação básica completa
- ✅ Metadados formais estabelecidos

## Datas Importantes

| Evento | Data | Descrição |
|--------|------|-----------|
| Criação do Repositório | 2026 | Início do projeto |
| Emissão do Certificado | 2026-02-04 | Primeira versão certificada |
| Próxima Revisão | [TBD] | Revisão programada |

## Ciclo de Vida do Documento

**Fase Atual:** Ativo  

### Fases Possíveis:
1. **Rascunho** → Em desenvolvimento
2. **Revisão** → Sob análise
3. **Ativo** → Em vigor (fase atual)
4. **Supersedido** → Substituído por versão mais recente
5. **Revogado** → Invalidado
6. **Arquivado** → Preservado para referência histórica

## Timestamp Criptográfico

**Data de Emissão (ISO 8601):** 2026-02-04T00:00:00Z  
**Timezone:** UTC

Para verificação independente de timestamp:
```bash
# Verificar data do commit no Git
git log --format="%ai %H" -- proof_certificate/
```

## Política de Atualização

### Atualizações Menores (PATCH)
- Correções de erros tipográficos
- Esclarecimentos de documentação
- Atualizações de links
- **Frequência:** Conforme necessário

### Atualizações Médias (MINOR)
- Adição de novas seções
- Expansão de documentação existente
- Melhorias de compatibilidade
- **Frequência:** Conforme desenvolvimento

### Atualizações Maiores (MAJOR)
- Reestruturação fundamental
- Mudanças de escopo
- Alterações incompatíveis
- **Frequência:** Rara, apenas quando necessário

## Versionamento do Conteúdo

Além da versão do certificado, o conteúdo é versionado através do Git:

- **Commit Hash:** Identificador único de cada estado
- **Tags Git:** Marcos importantes (v1.0.0, v2.0.0, etc.)
- **Branches:** Desenvolvimento paralelo quando necessário

## Retrocompatibilidade

**Política:** Manter retrocompatibilidade sempre que possível

Quando mudanças incompatíveis forem necessárias:
1. Documentar claramente as mudanças
2. Fornecer guia de migração
3. Manter versões antigas acessíveis
4. Atualizar certificado com nova versão MAJOR

## Depreciação

Antes de remover ou alterar significativamente qualquer componente:
1. Anunciar depreciação com antecedência
2. Marcar como "deprecated" na documentação
3. Fornecer alternativas
4. Manter suporte por pelo menos uma versão MINOR

## Cronograma de Revisão

**Revisão Regular:** Anualmente ou quando houver mudanças significativas  
**Próxima Revisão Programada:** 2027-02-04 ou antes, se necessário

## Preservação Histórica

Todas as versões anteriores do certificado serão:
- Mantidas no histórico Git
- Acessíveis via tags
- Documentadas em `governance/superseded_certificates.md`

## Validade Temporal

**Válido desde:** 2026-02-04  
**Válido até:** Supersedido por nova versão ou revogado  
**Revisão Recomendada:** Anualmente

## Data de Expiração

**Status:** Sem expiração automática

Este certificado permanece válido até:
- Emissão de versão supersedente
- Revogação explícita
- Descoberta de erro fundamental

---

**Última Atualização:** 2026-02-04  
**Próxima Revisão:** 2027-02-04 ou conforme necessário

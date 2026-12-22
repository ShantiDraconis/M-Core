# Política de Versionamento

## Sistema de Versionamento

**Padrão:** Semantic Versioning 2.0.0 (SemVer)  
**Formato:** MAJOR.MINOR.PATCH  
**Versão Atual:** 1.0.0

---

## Significado das Versões

### MAJOR (X.0.0)

**Incrementa quando:**
- Mudanças incompatíveis ou reestruturação fundamental
- Alteração de escopo significativa
- Mudanças que invalidam versões anteriores
- Descoberta de erro fundamental que requer refazer

**Exemplo:** 1.0.0 → 2.0.0

**Implicações:**
- Certificado anterior pode ser supersedido
- Retrocompatibilidade não garantida
- Revisão completa recomendada

### MINOR (x.Y.0)

**Incrementa quando:**
- Adições de conteúdo compatíveis
- Expansões de documentação
- Novos níveis de verificação
- Melhorias que não quebram compatibilidade

**Exemplo:** 1.0.0 → 1.1.0

**Implicações:**
- Retrocompatibilidade mantida
- Versões anteriores ainda válidas
- Adições, não mudanças fundamentais

### PATCH (x.y.Z)

**Incrementa quando:**
- Correções de erros tipográficos
- Esclarecimentos de documentação
- Correções de links
- Pequenas melhorias de formatação

**Exemplo:** 1.0.0 → 1.0.1

**Implicações:**
- Sem mudança de conteúdo substancial
- Compatibilidade total
- Atualizações triviais

---

## Processo de Versionamento

### Para Mudanças MAJOR

1. **Planejamento**
   - Documentar razões para mudança major
   - Avaliar impacto em usuários
   - Preparar guia de migração

2. **Implementação**
   - Fazer mudanças necessárias
   - Atualizar toda documentação afetada
   - Criar nova tag Git

3. **Comunicação**
   - Anunciar nova versão major
   - Explicar mudanças
   - Fornecer guia de migração
   - Marcar versão anterior como supersedida

4. **Documentação**
   - Atualizar `superseded_certificates.md`
   - Manter versões antigas acessíveis
   - Documentar motivos da mudança

### Para Mudanças MINOR

1. Fazer adições compatíveis
2. Atualizar documentação relevante
3. Criar nova tag Git
4. Anunciar melhorias

### Para Mudanças PATCH

1. Fazer correções
2. Atualizar arquivos afetados
3. Criar nova tag Git (opcional para patches triviais)
4. Commit com mensagem clara

---

## Tags e Releases Git

### Convenção de Tags

**Formato:** `v{MAJOR}.{MINOR}.{PATCH}`

**Exemplos:**
- `v1.0.0` - Lançamento inicial
- `v1.1.0` - Primeira atualização minor
- `v1.0.1` - Primeira correção patch

### Criação de Tags

```bash
# Tag anotada (recomendado)
git tag -a v1.0.0 -m "Initial certificate release"
git push origin v1.0.0

# Tag de release
git tag -a v1.1.0 -m "Added extended verification"
git push origin v1.1.0
```

### GitHub Releases

Cada versão MAJOR e MINOR deve ter uma GitHub Release:
- Título: "Version X.Y.Z"
- Descrição: Changelog e notas de release
- Anexos: Bundles de exportação (ZIP, TAR.GZ)

---

## Changelog

### Manutenção de Changelog

**Arquivo:** `CHANGELOG.md` (a ser criado se necessário)

**Formato:**
```markdown
# Changelog

## [1.1.0] - YYYY-MM-DD
### Added
- Nova funcionalidade

### Changed
- Mudanças em funcionalidade existente

### Fixed
- Correções de bugs

## [1.0.0] - 2026-02-04
### Added
- Lançamento inicial do certificado
```

---

## Retrocompatibilidade

### Política de Retrocompatibilidade

**Garanta:** Versões MINOR e PATCH mantêm retrocompatibilidade  
**Não garanta:** Versões MAJOR podem quebrar compatibilidade

### Testes de Compatibilidade

Antes de cada release:
- Verificar que adições não quebram uso existente
- Testar com ferramentas dependentes
- Validar que documentação anterior ainda é válida

---

## Depreciação

### Processo de Depreciação

**Antes de remover funcionalidade:**

1. **Anúncio (versão N)**
   - Marcar como "deprecated"
   - Documentar em changelog
   - Fornecer alternativa

2. **Período de Transição (versões N+1, N+2)**
   - Manter funcionalidade deprecated
   - Avisos em documentação
   - Suporte a migrações

3. **Remoção (versão N+3)**
   - Remover em nova versão MAJOR
   - Documentar remoção
   - Atualizar guias de migração

---

## Versionamento de Dependências

### Dependências Externas

Se o certificado depender de ferramentas externas:
- Documentar versões compatíveis
- Testar com versões especificadas
- Atualizar quando necessário

**Exemplo:**
```
Lean: 4.x
Coq: 8.x
Git: 2.x+
```

---

## Histórico de Versões

### v1.0.0 (2026-02-04)

**Status:** Ativo  
**Tipo:** Initial Release  

**Adições:**
- Estrutura completa de 9 níveis
- Documentação completa
- Stubs computacionais
- Sistema de governança

**Mudanças:** N/A (primeira versão)  
**Correções:** N/A (primeira versão)

---

## Roadmap de Versões Futuras

### v1.1.0 (Planejado)

**Possíveis adições:**
- Expansão de stubs computacionais
- Exemplos adicionais
- Tutoriais
- Testes automatizados

### v2.0.0 (Futuro)

**Possíveis mudanças major:**
- Reestruturação fundamental se necessário
- Formalização completa em Lean/Coq
- Integração com sistemas externos

---

## Comunicação de Versões

### Canais de Comunicação

**Para anunciar novas versões:**
1. GitHub Releases
2. README.md atualizado
3. Tags Git
4. Issues/Discussions relevantes

### Formato de Anúncio

```
# Version X.Y.Z Released

## What's New
- Feature 1
- Feature 2

## Breaking Changes (if any)
- Change 1
- Migration guide: [link]

## Download
- [Release Page](link)
```

---

## Política de Suporte

### Versões Suportadas

**Suporte Ativo:**
- Versão MAJOR mais recente
- Última versão MINOR da MAJOR anterior

**Suporte de Segurança:**
- Correções críticas para versões antigas

**Sem Suporte:**
- Versões MAJOR antigas (exceto críticas)

---

## Declaração de Versionamento

**Este projeto segue Semantic Versioning 2.0.0 rigorosamente, com commits 
claros, tags apropriadas e changelog mantido, garantindo rastreabilidade 
completa de todas as mudanças ao longo do tempo.**

---

**Última Atualização:** 2026-02-04  
**Versão desta Política:** 1.0.0  
**Próxima Revisão:** Quando necessário

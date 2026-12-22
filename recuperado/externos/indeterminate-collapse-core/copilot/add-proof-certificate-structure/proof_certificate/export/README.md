# Exportação de Certificado

## Propósito

Este diretório contém informações sobre exportação do certificado completo 
para arquivamento, compartilhamento e submissão a plataformas acadêmicas.

---

## Pacotes de Exportação

### Formatos Disponíveis

#### 1. certificate_bundle.zip

**Conteúdo:** Todo o diretório `proof_certificate/`  
**Formato:** ZIP (compressão universal)  
**Uso:** Download rápido, compatibilidade ampla

**Como gerar:**
```bash
cd /home/runner/work/indeterminate-collapse-core/indeterminate-collapse-core
zip -r proof_certificate/export/certificate_bundle.zip proof_certificate/ \
  -x "proof_certificate/export/*"
```

#### 2. certificate_bundle.tar.gz

**Conteúdo:** Todo o diretório `proof_certificate/`  
**Formato:** TAR.GZ (padrão Unix/Linux)  
**Uso:** Arquivamento, preservação de metadados

**Como gerar:**
```bash
cd /home/runner/work/indeterminate-collapse-core/indeterminate-collapse-core
tar -czf proof_certificate/export/certificate_bundle.tar.gz \
  --exclude='proof_certificate/export' proof_certificate/
```

---

## Conteúdo dos Pacotes

### Estrutura Incluída

Todos os pacotes incluem:

```
proof_certificate/
├── CERTIFICATE.md
├── CERTIFICATE.json
├── CERTIFICATE.yaml
├── CHECKSUMS.sha256
├── SIGNATURE.asc
├── metadata/
├── proof_type/
├── proof_object/
├── dependencies/
├── verification/
├── computational/
├── audit/
├── issuance/
└── governance/
```

### Arquivos Excluídos

❌ Pacotes de exportação não incluem a si mesmos (evitar recursão)

---

## Uso dos Pacotes

### Para Arquivamento Pessoal

1. Download do pacote desejado
2. Armazenar em local seguro
3. Verificar integridade com checksums

### Para Zenodo

1. Baixar `certificate_bundle.zip`
2. Criar novo registro no Zenodo
3. Upload do arquivo
4. Preencher metadados (use CERTIFICATE.json como base)
5. Publicar e obter DOI

### Para ArXiv

1. Preparar documento principal (se aplicável)
2. Incluir link para repositório GitHub
3. Mencionar certificado nos metadados
4. Referenciar DOI do Zenodo (quando disponível)

### Para Submissão Institucional

1. Verificar requisitos da instituição
2. Adaptar formato se necessário
3. Incluir documentação de contexto
4. Fornecer links para repositório e certificado

---

## Metadados para Exportação

### Metadados Principais (de CERTIFICATE.json)

```json
{
  "title": "Indeterminate Collapse Core - Proof Certificate",
  "version": "1.0.0",
  "date": "2026-02-04",
  "authors": ["Draconis"],
  "license": "MIT",
  "repository": "https://github.com/ShantiDraconis/indeterminate-collapse-core",
  "description": "Formal certification of indeterminate collapse framework"
}
```

### Keywords Sugeridas

- Meta-mathematics
- Indeterminate collapse
- Structural certification
- I = 0/0
- Non-classical frameworks
- CORE framework

### Categorias Sugeridas

- Mathematics / Logic
- Foundations of Mathematics
- Meta-mathematics
- Formal Systems

---

## Verificação de Integridade

### Verificar Pacotes

```bash
# Verificar ZIP
unzip -t certificate_bundle.zip

# Verificar TAR.GZ
tar -tzf certificate_bundle.tar.gz

# Verificar checksums após extração
cd proof_certificate/
sha256sum -c CHECKSUMS.sha256
```

### Gerar Checksums dos Pacotes

```bash
# Checksums dos pacotes de exportação
cd proof_certificate/export/
sha256sum certificate_bundle.zip > bundles.sha256
sha256sum certificate_bundle.tar.gz >> bundles.sha256
```

---

## Plataformas de Destino

### Zenodo

**URL:** https://zenodo.org  
**Tipo:** Repositório de dados abertos  
**Benefício:** DOI persistente, citável  
**Status:** Planejado

**Passos:**
1. Criar conta Zenodo
2. Novo upload
3. Selecionar certificado bundle
4. Preencher metadados
5. Publicar
6. Obter DOI
7. Atualizar certificado com DOI

### ArXiv

**URL:** https://arxiv.org  
**Tipo:** Preprint server  
**Benefício:** Visibilidade acadêmica  
**Status:** Opcional

**Nota:** ArXiv pode não aceitar apenas certificação; considerar artigo 
acompanhante.

### GitHub Releases

**Tipo:** Releases do repositório  
**Benefício:** Integrado ao repositório  
**Status:** Ativo

**Passos:**
1. Criar release para cada versão
2. Anexar bundles
3. Incluir release notes

---

## Automação de Exportação

### Script de Geração

**Arquivo:** `generate_export_bundles.sh` (a ser criado)

```bash
#!/bin/bash
# Script para gerar pacotes de exportação automaticamente

VERSION="1.0.0"
DATE=$(date +%Y-%m-%d)
EXPORT_DIR="proof_certificate/export"

# Criar diretório de exportação
mkdir -p "$EXPORT_DIR"

# Gerar ZIP
zip -r "$EXPORT_DIR/certificate_bundle_v${VERSION}.zip" proof_certificate/ \
  -x "proof_certificate/export/*"

# Gerar TAR.GZ
tar -czf "$EXPORT_DIR/certificate_bundle_v${VERSION}.tar.gz" \
  --exclude='proof_certificate/export' proof_certificate/

# Gerar checksums
cd "$EXPORT_DIR"
sha256sum certificate_bundle_v${VERSION}.* > bundles.sha256

echo "Export bundles generated successfully!"
echo "Files:"
ls -lh certificate_bundle_v${VERSION}.*
```

---

## CI/CD Integration

### GitHub Actions (Futuro)

Automação possível para gerar bundles em releases:

```yaml
# .github/workflows/create-release-bundles.yml
name: Create Release Bundles

on:
  release:
    types: [created]

jobs:
  bundle:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v2
      - name: Create bundles
        run: |
          zip -r certificate_bundle.zip proof_certificate/
          tar -czf certificate_bundle.tar.gz proof_certificate/
      - name: Upload to release
        uses: actions/upload-release-asset@v1
        # ... configuração ...
```

---

## Histórico de Exportações

### v1.0.0 (2026-02-04)

**Primeira exportação:** Estrutura completa certificada  
**Formatos:** ZIP, TAR.GZ  
**Destinos:** GitHub, (Zenodo planejado)  
**DOI:** [A ser atribuído]

---

## Licenciamento de Exportações

**Licença:** MIT (mesmo do projeto)  
**Citação Requerida:** Sim  
**Uso Comercial:** Permitido conforme MIT  
**Modificações:** Permitidas conforme MIT

---

## Tamanho dos Pacotes

**Estimativa (v1.0.0):**
- Certificado completo: ~100-200 KB (texto)
- ZIP: ~30-50 KB (comprimido)
- TAR.GZ: ~25-40 KB (comprimido)

**Nota:** Tamanhos pequenos facilitam distribuição e arquivamento.

---

## Suporte e Questões

**Para questões sobre exportação:**
- Abrir issue no GitHub
- Marcar com label "export" ou "distribution"
- Descrever caso de uso específico

---

## Declaração

**Pacotes de exportação são fornecidos para facilitar arquivamento, citação 
e compartilhamento do certificado, mantendo integridade através de checksums 
e assinaturas, com compatibilidade com plataformas acadêmicas padrão.**

---

**Última Atualização:** 2026-02-04  
**Versão dos Pacotes:** 1.0.0  
**Status:** Documentado (pacotes a serem gerados sob demanda)

# Política de Revogação

## Propósito

Este documento estabelece o processo e critérios para revogação do certificado 
em caso de descoberta de erro fundamental ou outro motivo crítico.

---

## Condições para Revogação

### Razões Válidas para Revogação

#### R1: Contradição Fundamental

**Condição:** Descoberta de contradição lógica fundamental no framework CORE

**Exemplo:** Prova de que I implica tanto P quanto ¬P

**Ação:** Revogação imediata

#### R2: Erro nas Definições

**Condição:** Erro fundamental nas definições básicas que invalida o framework

**Exemplo:** Definição de I é incoerente ou mal-formada

**Ação:** Revogação seguida de correção

#### R3: Fraude ou Desonestidade

**Condição:** Descoberta de plágio, fraude ou desonestidade intencional

**Exemplo:** Trabalho copiado sem atribuição

**Ação:** Revogação permanente

#### R4: Reivindicações Inválidas

**Condição:** Descoberta de que reivindicações no certificado são falsas

**Exemplo:** Verificação alegada não foi realmente realizada

**Ação:** Revogação imediata

---

## Condições NÃO Suficientes para Revogação

### O Que NÃO Causa Revogação

❌ **Críticas ou objeções** - Não causam revogação automática  
❌ **Extensões ou melhorias** - Novas versões supersedm, não revogam  
❌ **Mudanças de opinião** - Não justificam revogação  
❌ **Descoberta de limitações** - Limitações já são documentadas  
❌ **Trabalhos relacionados** - Descoberta de trabalhos similares não revoga

---

## Processo de Revogação

### Fase 1: Investigação

**Quando receber alegação de problema:**

1. **Registro**
   - Documentar alegação em issue do GitHub
   - Marcar como "potential revocation issue"

2. **Análise**
   - Avaliar severidade
   - Verificar validade da alegação
   - Consultar especialistas se necessário

3. **Decisão Preliminar**
   - Determinar se revogação é necessária
   - Documentar raciocínio

**Prazo:** Máximo 30 dias para decisão preliminar

### Fase 2: Comunicação

**Se revogação for decidida:**

1. **Anúncio Público**
   - Publicar anúncio no README
   - Criar issue pinned no GitHub
   - Atualizar CERTIFICATE.md

2. **Explicação**
   - Documentar razões claras
   - Fornecer evidências
   - Explicar processo

3. **Transparência**
   - Manter histórico completo
   - Não deletar ou ocultar conteúdo
   - Marcar claramente como revogado

### Fase 3: Documentação

1. **Atualizar Arquivos**
   - Adicionar banner de revogação em CERTIFICATE.md
   - Atualizar status em CERTIFICATE.json e .yaml
   - Documentar em `superseded_certificates.md`

2. **Manter Acesso**
   - Manter certificado revogado acessível
   - Incluir explicação de revogação
   - Não apagar histórico

3. **Registro Permanente**
   - Adicionar entrada em `audit_trail.md`
   - Criar tag Git `v1.0.0-REVOKED`
   - Documentar em changelog

---

## Formato de Revogação

### Banner de Revogação

```markdown
⛔ **CERTIFICADO REVOGADO** ⛔

**Data de Revogação:** YYYY-MM-DD
**Razão:** [Descrição clara da razão]
**Detalhes:** [Link para documentação completa]

Este certificado foi revogado e não deve ser considerado válido.
Para versão atual, veja: [link]
```

### Atualização de Status

**CERTIFICATE.json:**
```json
{
  "status": "REVOKED",
  "revocation_date": "YYYY-MM-DD",
  "revocation_reason": "Description",
  "superseded_by": "v2.0.0" // se aplicável
}
```

---

## Tipos de Revogação

### Revogação Total

**Quando:** Erro fundamental invalida todo o certificado

**Ação:**
- Marcar certificado completo como revogado
- Não emitir nova versão até correção fundamental
- Documentar extensivamente

### Revogação Parcial

**Quando:** Erro afeta apenas partes do certificado

**Ação:**
- Marcar seções afetadas
- Emitir versão corrigida (nova MAJOR)
- Manter partes válidas

---

## Revogação vs. Supersedência

### Supersedência (Normal)

**Situação:** Nova versão melhora/expande versão anterior  
**Versão Antiga:** Permanece válida, mas ultrapassada  
**Uso:** Nova versão recomendada, antiga ainda aceitável

### Revogação (Crítica)

**Situação:** Erro fundamental descoberto  
**Versão Antiga:** Inválida e não deve ser usada  
**Uso:** Apenas nova versão (se houver) é válida

---

## Responsabilidades

### Responsabilidade do Autor

**O autor compromete-se a:**
- ✅ Investigar sérias alegações
- ✅ Revogar se erro fundamental for confirmado
- ✅ Comunicar claramente razões
- ✅ Manter transparência total
- ✅ Não ocultar erros

### Responsabilidade da Comunidade

**Usuários devem:**
- ✅ Reportar erros sérios
- ✅ Fornecer evidências
- ✅ Ser construtivos
- ✅ Verificar status antes de usar

---

## Precedentes e Exemplos

### Exemplo Hipotético 1: Contradição Descoberta

**Situação:** Prova demonstra que definição de I é contraditória  
**Ação:** Revogação imediata de v1.0.0  
**Resultado:** Trabalho em v2.0.0 com correção fundamental

### Exemplo Hipotético 2: Erro de Documentação

**Situação:** Erro tipográfico na documentação  
**Ação:** Correção via PATCH (v1.0.1), não revogação  
**Resultado:** Versão corrigida, original ainda válido

---

## Registro de Revogações

### Status Atual

**Data:** 2026-02-04  
**Revogações Realizadas:** 0  
**Status do Certificado:** ATIVO

### Histórico de Revogações

[Nenhuma revogação até o momento]

**Formato para registrar:**
```
### Revogação REV-XXXX

**Data:** YYYY-MM-DD
**Versão Afetada:** X.Y.Z
**Razão:** [Descrição]
**Detalhes:** [Link para documentação]
**Status:** Revogado permanentemente / Supersedido por versão X.Y.Z
```

---

## Apelo de Revogação

### Processo de Apelo

Se alguém discordar de uma revogação:

1. **Submeter Apelo**
   - Abrir issue no GitHub
   - Fornecer argumentação detalhada
   - Incluir evidências

2. **Revisão**
   - Autor revisa argumentos
   - Consulta especialistas se necessário
   - Toma decisão final

3. **Resultado**
   - Decisão documentada publicamente
   - Ação tomada (manter ou reverter revogação)
   - Transparência total

---

## Prevenção de Revogação

### Práticas para Minimizar Risco

**Durante desenvolvimento:**
- ✅ Verificação cuidadosa
- ✅ Revisão múltipla
- ✅ Documentação clara de limitações
- ✅ Honestidade sobre incertezas

**Após publicação:**
- ✅ Monitorar feedback
- ✅ Responder a críticas
- ✅ Investigar alegações
- ✅ Corrigir rapidamente erros menores

---

## Declaração de Política

**Esta política de revogação garante que, em caso de descoberta de erro 
fundamental, o certificado será prontamente revogado com transparência total, 
protegendo a integridade do trabalho e dos usuários.**

**Revogação não é falha, mas compromisso com honestidade e responsabilidade 
científica.**

---

**Última Atualização:** 2026-02-04  
**Versão desta Política:** 1.0.0  
**Status:** Ativa

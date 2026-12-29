#!/usr/bin/env python3
"""Lei Universal de Integridade Vetorial (mcore.vetor.v1) nos JSON do M-Core.

Todo `null`, "PARAMETER_UNRESOLVED", "UNDETERMINED" ou "?" continua no lugar como projeção escalar
(nenhum leitor existente quebra) e ganha ao lado o vetor estrutural completo

    V = (v, D, C, S, O, L, U, M, R, Λ, K, I, E)

em `<chave>_vetor` (ou, para itens de lista, em `<chave>_vetores[<índice>]`).

Regras:
* nenhum valor é inventado: cada componente é `determinado` (com a base na fonte), `indeterminado`
  (com a expressão e a condição de resolução) ou `nao_aplicavel` (com o motivo);
* o vetor guarda o caminho e o valor da projeção escalar a que está vinculado;
* o contexto vem dos campos irmãos da própria fonte (motivo, estado, enunciado, regra...);
* o vetor não contém `null`;
* a operação é idempotente: vetores antigos são descartados e refeitos a partir da projeção atual;
  um vetor cuja projeção deixou de ser lacuna é removido.

JSON de configuração de ferramenta (lake-manifest.json, package*.json, *.schema.json) também fica intacto,
com vetores laterais.
JSONL: cada linha é um documento; o ponteiro começa no número da linha. YAML e CSV não são reescritos:
os vetores ficam em `registro/vetores_laterais/<caminho>.json`, presos ao sha256 do arquivo. Valores
convencionais de operações fora do domínio (Mathlib `x/0 = 0`, `log 0 = 0`, `√x = 0` para `x ≤ 0`; IEEE-754
NaN/±inf) que a fonte lista em `divergem` ganham vetor com o fato clássico e as duas convenções.

Arquivos cujo sha256 está fixado em outro arquivo (SHA256SUMS de certificado, instantâneo congelado) não são
alterados: os vetores deles ficam em `registro/vetores_fixados/<caminho>`, indexados pelo ponteiro JSON
da projeção e presos ao sha256 do arquivo.

O lado Lean da mesma lei está em `ATK/VetorEstrutural.lean` (`Evidencia`, `VetorZero`, `VetorTerminal`).

Uso:
    python3 atk-kernel/mcnf/vetor_estrutural.py aplicar   [--escopo | ARQ...]
    python3 atk-kernel/mcnf/vetor_estrutural.py verificar [--escopo | ARQ...]   # sai 1 se houver problema
    python3 atk-kernel/mcnf/vetor_estrutural.py remover   ARQ...
"""
import csv
import io
import json
import math
import os
import sys

LEI = "mcore.vetor.v1"
RAIZ = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ESCOPO = os.path.join(RAIZ, "registro", "VETOR_ESTRUTURAL_ESCOPO.json")
COMPONENTES = ("v", "D", "C", "S", "O", "L", "U", "M", "R", "Λ", "K", "I", "E")
MARCADORES = {"PARAMETER_UNRESOLVED", "UNDETERMINED", "?", "NA"}
SUF, SUF_LISTA = "_vetor", "_vetores"
# Registros de proveniência de uma substituição já feita: o valor atual tem o próprio vetor.
CHAVES_EXCLUIDAS = {"valor_anterior", "valor_novo"}

META_GITHUB = {"allow_auto_merge", "allow_merge_commit", "allow_rebase_merge", "allow_squash_merge",
               "allow_update_branch", "master_branch", "is_code_search_indexed"}
META_PROVENIENCIA = {
    "cursor", "commit", "blob", "path", "linha", "line", "lines", "source_path", "source_commit",
    "source_blob", "source_of_truth_commit", "ultimo_commit", "subDir", "run", "kernel_run", "toolchain",
    "manifest", "hash", "certificate_hash", "print_axioms", "bundle", "doc", "note", "notes",
    "alvo_arquivo", "alvo_linha", "fonte", "referencia", "import", "scope", "escopo",
    "historical_certificate_reference", "cadeia_certificada_historica", "candidato_historico",
}
ESTADO_LOGICO = {
    "estado", "state", "status", "estado_da_obrigacao", "estado_registro", "booleano", "alerta",
    "FINAL_ROOT", "final_root", "FINAL_ROOT_MATH", "final_root_math", "finalRoot", "terminal",
    "fidelity", "statement_ref", "positive", "negative", "terminal_witness", "unknown",
    "exact_mapping", "logical", "observed", "cause", "linking", "producer_equivalence", "equivalencia",
    "equivalencia_no_tsv", "model_link", "link", "completude", "external_input_status", "endpoint",
    "final_fail", "root",
}
PARAMETRO = {
    "p", "q", "c", "limit", "integral", "initial", "residual", "rate", "value", "numeric",
    "numeric_scope", "source_recovery_fraction", "certificate_recovery_fraction", "modular_zero",
    "haar", "fibonacci", "unique_after_semantic_deduplication", "violating_integer", "energy",
    "residue", "delta",
}
TERMO_FORMAL = {
    "witness", "data", "law", "formal", "obligations", "theorem_candidates", "preferred",
    "candidate_node", "statement_candidate", "proof_source_candidate", "explicit_argument_steps",
    "declaracao", "declaration", "candidate", "certificate", "proof", "proof_term", "term", "termo",
    "termo_kernel", "theorem", "statement", "enunciado", "cadeia", "cadeia_certificada",
    "composicao_condicional", "outro", "hipoteses", "parametro_que_falta", "named", "remaining",
    "exact_missing", "certifiedInhabitant", "inhabitant", "parametros", "dependencias",
    "certificado_exigido", "alvo", "evidence", "producer", "consumer", "produtor", "consumidor", "lean",
}
# Campos irmãos que a fonte usa para identificar ou explicar o valor (copiados, nunca inventados).
CONTEXTO = (
    "id", "nome", "name", "problem", "problema", "linha_problema", "kind", "tipo", "category", "papel",
    "enunciado", "enunciado_lean", "statement", "lean", "expression", "produtor", "obrigacao",
    "obrigacao_registro", "reason", "motivo", "logical_reason", "status", "state", "estado",
    "verification_status", "classification", "nota", "note", "closes_when", "promotion", "condicao",
    "condition", "missing", "faltam", "vinculo", "path", "declaration", "teorema", "modulo",
)
ESTADOS_PADRAO = ["OPEN_MATH", "PARAMETER_UNRESOLVED", "WITNESS_REQUIRED", "PROOF_REQUIRED",
                  "VERIFICATION_REQUIRED", "REFUTED", "VERIFIED", "CLOSED_MATH"]


def lacuna(x):
    if isinstance(x, float) and (math.isnan(x) or math.isinf(x)):
        return True
    return x is None or (isinstance(x, str) and x.strip() in MARCADORES)


def eh_vetor(x):
    return isinstance(x, dict) and x.get("lei") == LEI


def eh_mapa_de_vetores(x):
    return isinstance(x, dict) and bool(x) and all(eh_vetor(v) for v in x.values())


def vocabulario(chave):
    """Listas que enumeram estados permitidos: o marcador ali é nome de estado, não lacuna."""
    return isinstance(chave, str) and chave.startswith("estados")


def ponteiro(partes):
    return "/" + "/".join(str(p).replace("~", "~0").replace("/", "~1") for p in partes) if partes else ""


def projecao_texto(x):
    return "null" if x is None else str(x)


def curto(x, n=300):
    if isinstance(x, str):
        return x if len(x) <= n else x[:n] + "…"
    if isinstance(x, list):
        itens = [curto(i, 120) for i in x[:8] if isinstance(i, (str, int, float, bool)) and not lacuna(i)]
        return itens + (["…"] if len(x) > 8 else [])
    return x


def contexto(pai, chave):
    if not isinstance(pai, dict):
        return {}
    c = {}
    for k in CONTEXTO:
        if k == chave or k not in pai:
            continue
        v = pai[k]
        if lacuna(v) or not isinstance(v, (str, int, float, bool, list)):
            continue
        if isinstance(v, list) and not all(isinstance(i, (str, int, float, bool)) for i in v):
            continue
        v = curto(v)
        if v != [] and v != "":
            c[k] = v
    return c


def classe_da_lacuna(chave, arquivo=""):
    if os.path.basename(arquivo) == "lake-manifest.json" and chave == "subDir":
        return "configuracao_ferramenta"
    if chave in META_GITHUB:
        return "metadado_github"
    if chave in META_PROVENIENCIA:
        return "metadado_proveniencia"
    if chave in ESTADO_LOGICO:
        return "estado_logico"
    if chave in PARAMETRO:
        return "parametro_matematico"
    if chave in TERMO_FORMAL:
        return "termo_formal"
    return "sem_semantica_declarada"


def det(valor, base):
    return {"estado": "determinado", "valor": valor, "base": base}


def ind(expressao, condicao):
    return {"estado": "indeterminado", "expressao": expressao, "condicao_de_resolucao": condicao}


def na(motivo):
    return {"estado": "nao_aplicavel", "motivo": motivo}


def regra_de_dependencia(raiz, pai):
    """FINAL_ROOT_UNDETERMINED_PARAMETERS: a regra declarada no próprio arquivo para a categoria."""
    if not (isinstance(raiz, dict) and isinstance(raiz.get("dependency_rules"), dict) and isinstance(pai, dict)):
        return None
    regras = raiz["dependency_rules"]
    nome = str(pai.get("path", "")).rstrip("/").split("/")[-1]
    if nome in regras:
        return f"{nome} = {regras[nome]}"
    if pai.get("category") == "model_candidate" and "p_q_c" in regras:
        return regras["p_q_c"]
    if pai.get("category") == "terminal" and "terminal" in regras:
        return regras["terminal"]
    return None


def rotulo_de(chave, onde, pai):
    """Nome legível da lacuna; em registros {path, value} o parâmetro é o `path`, não a chave `value`."""
    if chave == "value" and isinstance(pai, dict) and isinstance(pai.get("path"), str) and pai["path"]:
        dono = pai.get("problem") or pai.get("problema")
        return f"'{pai['path']}'" + (f" ({dono})" if isinstance(dono, str) else "") + f" em {onde}"
    return f"'{chave}' em {onde or '/'}"


def componentes(classe, chave, onde, ctx, raiz, rotulo):
    if classe == "configuracao_ferramenta":
        comp = {k: na("configuração de ferramenta, não é grandeza matemática") for k in COMPONENTES}
        comp["v"] = det("pacote na raiz do repositório (campo opcional subDir ausente: Option.none)",
                        "formato lake-manifest do Lake: subDir? : Option FilePath")
        comp["E"] = na("configuração de ferramenta; não é evidência de obrigação matemática")
        return comp
    if classe in ("metadado_github", "metadado_proveniencia"):
        motivo = ("metadado de repositório do GitHub" if classe == "metadado_github"
                  else "metadado de proveniência ou de infraestrutura")
        if chave == "cursor":
            v = det("nenhum cursor de continuação registrado", "valor null gravado pelo inventário paginado")
        else:
            v = ind(f"valor do metadado {rotulo}", "nova leitura da fonte que produz o campo")
        comp = {k: na(f"{motivo}, não é grandeza matemática") for k in COMPONENTES}
        comp["v"] = v
        comp["E"] = na("campo de metadado; não é evidência de obrigação matemática")
        return comp
    if classe == "estado_logico":
        estados = raiz.get("estados_permitidos") if isinstance(raiz, dict) else None
        dominio = (det(estados, "estados_permitidos do próprio arquivo")
                   if isinstance(estados, list) and estados and not any(e is None for e in estados)
                   else ind("conjunto de estados do esquema do arquivo",
                            f"declaração do esquema; o registro M-Core usa {', '.join(ESTADOS_PADRAO)}"))
        enun = ctx.get("enunciado") or ctx.get("enunciado_lean") or ctx.get("statement") or ctx.get("lean") \
            or ctx.get("expression") or ctx.get("produtor") or ctx.get("obrigacao") or ctx.get("id") \
            or f"enunciado associado a {rotulo}"
        return {
            "v": ind(f"valor lógico de {rotulo}",
                     "evidência de kernel: prova do enunciado (VERIFIED/CLOSED_MATH) ou da negação (REFUTED)"),
            "D": dominio,
            "C": det("proposicional (estado lógico de enunciado)", "classe da chave"),
            "S": na("estado lógico não tem sinal"),
            "O": na("estado lógico não tem orientação de aproximação"),
            "L": na("estado lógico não tem cota numérica"),
            "U": na("estado lógico não tem cota numérica"),
            "M": na("estado lógico não tem multiplicidade"),
            "R": ind(f"obrigação em aberto associada a {rotulo}", "fechamento ou refutação dessa obrigação"),
            "Λ": na("estado discreto, sem comportamento assintótico"),
            "K": det("resolução por evidência: provada | refutada | indeterminada",
                     "ATK.VetorEstrutural.Evidencia (atk-kernel/ATK/VetorEstrutural.lean)"),
            "I": det("VERIFIED/CLOSED_MATH só com resultado de kernel do enunciado original",
                     "regra do registro (tests/python/test_registro_unico.py)"),
            "E": {"estado": "indeterminada", "enunciado": enun,
                  "condicao_de_resolucao": "prova ou refutação no kernel do enunciado original"},
        }
    if classe == "parametro_matematico":
        regra = regra_de_dependencia(raiz, ctx.get("_pai"))
        expr = f"parâmetro {rotulo}" + (f"; regra na fonte: {regra}" if regra else "")
        cond = "definição exata do parâmetro no modelo e cálculo ou prova" + (
            "; existência do parâmetro ainda não estabelecida" if regra and "existence not established" in regra else "")
        return {
            "v": ind(expr, cond),
            "D": ind(f"domínio de {rotulo}", "definição do modelo que produz o parâmetro"),
            "C": (det("booleano (pertinência à sequência de Fibonacci)", "nome do campo")
                  if chave == "fibonacci" else ind(f"classe numérica de {rotulo}", "definição do parâmetro")),
            "S": ind(f"sinal de {rotulo}", "cota inferior demonstrada"),
            "O": ind(f"orientação de aproximação de {rotulo}", "comportamento assintótico demonstrado"),
            "L": ind(f"cota inferior de {rotulo}", "demonstração"),
            "U": ind(f"cota superior de {rotulo}", "demonstração"),
            "M": ind(f"multiplicidade de {rotulo}", "definição do objeto (zero de função ou de limite)"),
            "R": ind(f"resíduo de {rotulo}", "distância exata ao valor terminal"),
            "Λ": ind(f"comportamento assintótico de {rotulo}",
                     "um dos estados de ATK.IndeterminacyStates.Estado7 com prova de Comporta"),
            "K": ind(f"operador que produz {rotulo}", "definição do produtor"),
            "I": ind(f"invariante preservado por {rotulo}", "demonstração"),
            "E": {"estado": "indeterminada", "enunciado": expr,
                  "condicao_de_resolucao": "valor ou cota demonstrados e vinculados ao problema original"},
        }
    if classe == "termo_formal":
        return {
            "v": ind(f"termo formal {rotulo} não identificado",
                     "identificação do enunciado ou termo Lean e verificação no kernel"),
            "D": ind("tipo Lean do termo", "identificação do termo"),
            "C": det("termo formal (Lean)", "classe da chave"),
            "S": na("termo formal, não grandeza numérica"),
            "O": na("termo formal, não grandeza numérica"),
            "L": na("termo formal, não grandeza numérica"),
            "U": na("termo formal, não grandeza numérica"),
            "M": na("termo formal, não grandeza numérica"),
            "R": ind(f"termo ausente em {rotulo}", "extração ou construção do termo"),
            "Λ": na("termo formal, sem comportamento assintótico"),
            "K": ind("operador de extração ou construção do termo", "procedimento que preenche o campo na fonte"),
            "I": det("o termo tem de corresponder ao enunciado original, sem hipótese oculta",
                     "integridade demonstrativa"),
            "E": {"estado": "indeterminada", "enunciado": f"existência e verificação do termo {rotulo}",
                  "condicao_de_resolucao": "termo verificado no kernel com axiomas padrão"},
        }
    comp = {k: ind(f"componente {k} de {rotulo}", "a fonte não declara a semântica do campo; determinar pela fonte")
            for k in COMPONENTES}
    comp["v"] = ind(f"valor de {rotulo}", "a fonte não declara a semântica do campo; determinar pela fonte")
    comp["E"] = {"estado": "indeterminada", "enunciado": f"valor de {rotulo}",
                 "condicao_de_resolucao": "semântica declarada pela fonte e valor determinado"}
    return comp


def vetor(arquivo, partes, chave, valor, pai, raiz):
    onde = ponteiro(partes)
    ctx = contexto(pai, chave)
    classe = classe_da_lacuna(chave, arquivo)
    ctx_interno = dict(ctx, _pai=pai)
    comp = componentes(classe, chave, onde, ctx_interno, raiz, rotulo_de(chave, onde, pai))
    explicacao = {k: ctx[k] for k in ("reason", "motivo", "logical_reason", "status", "state", "estado",
                                      "verification_status", "classification", "nota", "note") if k in ctx}
    origem = f"{arquivo} grava {projecao_texto(valor)} em {onde}"
    if explicacao:
        origem += "; explicação na fonte: " + "; ".join(f"{k}={v}" for k, v in explicacao.items())
    condicao = {
        "configuracao_ferramenta": "nenhuma: o valor está determinado pelo formato da ferramenta",
        "metadado_github": "nova leitura do repositório pela API do GitHub",
        "metadado_proveniencia": "nova leitura da fonte que produz o campo",
        "estado_logico": "evidência de kernel do enunciado original ou da negação",
        "parametro_matematico": "valor exato, expressão simbólica exata, cotas demonstradas ou equivalência certificada",
        "termo_formal": "termo identificado e verificado no kernel",
        "sem_semantica_declarada": "semântica do campo declarada pela fonte e valor determinado",
    }[classe]
    v = {"lei": LEI, "classe_da_lacuna": classe,
         "projecao_escalar": {"caminho": onde, "valor": projecao_texto(valor)}}
    v.update(comp)
    if ctx:
        v["contexto_na_fonte"] = ctx
    v["origem"] = origem
    v["condicao_de_resolucao"] = condicao
    return v


# Valores convencionais de operações fora do domínio. A fonte declara quais divergem (campo `divergem`);
# o vetor registra o fato clássico, a convenção da Mathlib e a do IEEE-754, sem tomar a convenção por valor.
MAPAS_CONVENCIONAIS = ("mathlib_valor_lixo", "ieee754")
CONVENCOES = {
    "0/0": {
        "natureza": "indeterminacao",
        "classico": "forma indeterminada 0/0: o limite de f/g com f, g → 0 depende das trajetórias "
                    "(f ~ a·t^m, g ~ b·t^n ⇒ f/g ~ (a/b)·t^(m−n))",
        "mathlib": "x / 0 = 0 (div_zero): convenção, não é limite",
        "ieee754": "NaN",
        "D": "a divisão x/y exige y ≠ 0; (0, 0) está fora do domínio",
        "K": "divisão",
        "Λ": None,
    },
    "1/0": {
        "natureza": "infinito",
        "classico": "1/t → +∞ quando t → 0⁺ e 1/t → −∞ quando t → 0⁻; 1/0 não é definido em ℝ",
        "mathlib": "1 / 0 = 0 (div_zero): convenção, não é limite",
        "ieee754": "+inf (com +0 no denominador)",
        "D": "a divisão x/y exige y ≠ 0",
        "S": "+ quando t → 0⁺, − quando t → 0⁻",
        "O": "bilateral, com limites laterais distintos (+∞ e −∞)",
        "L": "ilimitada inferiormente quando t → 0⁻",
        "U": "ilimitada superiormente quando t → 0⁺",
        "M": "polo simples de 1/t em 0 (ordem 1)",
        "K": "divisão",
        "Λ": "maisInf em t → 0⁺ e menosInf em t → 0⁻ (ATK.IndeterminacyStates.Estado7)",
    },
    "log(0)": {
        "natureza": "infinito",
        "classico": "log t → −∞ quando t → 0⁺; log 0 não é definido em ℝ",
        "mathlib": "Real.log 0 = 0 (Real.log_zero): convenção, não é limite",
        "ieee754": "-inf",
        "D": "log real exige argumento > 0",
        "S": "− (log t < 0 para 0 < t < 1)",
        "O": "unilateral, t → 0⁺",
        "L": "ilimitada inferiormente quando t → 0⁺",
        "U": "log t < 0 para 0 < t < 1",
        "M": "singularidade logarítmica, não é polo",
        "K": "logaritmo natural",
        "Λ": "menosInf em t → 0⁺ (ATK.IndeterminacyStates.Estado7)",
    },
    "sqrt(-1)": {
        "natureza": "fora_do_dominio",
        "classico": "√ real não é definida para argumento negativo; em ℂ as raízes quadradas de −1 são ±i",
        "mathlib": "Real.sqrt (-1) = 0 (Real.sqrt_eq_zero_of_nonpos): convenção, não é valor",
        "ieee754": "NaN",
        "D": "√ real exige argumento ≥ 0; −1 está fora do domínio",
        "K": "raiz quadrada real",
        "Λ": "foraDominio (ATK.IndeterminacyStates.Estado7)",
    },
}


def vetor_convencional(arquivo, partes, mapa, expr, valor, pai):
    onde = ponteiro(partes)
    t = CONVENCOES.get(expr)
    regra = pai.get("regra") if isinstance(pai.get("regra"), str) else None
    rot = f"'{expr}' em {onde}"
    if t is None:
        comp = {k: ind(f"componente {k} de {rot}", "fato clássico da operação fora do domínio")
                for k in COMPONENTES}
        natureza = "sem_semantica_declarada"
    else:
        base = "análise real clássica"
        natureza = t["natureza"]
        fora = "fora do domínio real" if natureza == "fora_do_dominio" else None

        def campo(k, expr_ind, cond):
            if t.get(k):
                return det(t[k], base)
            if fora:
                return na(fora)
            return ind(expr_ind, cond)

        comp = {
            "v": det(t["classico"], base),
            "D": det(t["D"], base),
            "C": det("real (ℝ); a projeção ieee754 é binary64", "tipo dos operandos"),
            "S": campo("S", f"sinal do limite de {rot}", "trajetórias de numerador e denominador"),
            "O": campo("O", f"orientação de aproximação de {rot}", "trajetórias de numerador e denominador"),
            "L": campo("L", f"cota inferior perto da singularidade em {rot}", "trajetórias"),
            "U": campo("U", f"cota superior perto da singularidade em {rot}", "trajetórias"),
            "M": campo("M", f"ordem relativa m − n em {rot}", "ordens de f e de g"),
            "R": (ind(f"resíduo da comparação de escalas em {rot}", "próximos termos quando os dominantes se cancelam")
                  if natureza == "indeterminacao" else na("sem resíduo finito: divergência ou fora do domínio")),
            "Λ": det(t["Λ"], "ATK.IndeterminacyStates.Comporta") if t.get("Λ")
                 else ind(f"estado de {rot} em Estado7", "zero, finito, maisInf, menosInf ou oscila, conforme as trajetórias"),
            "K": det(t["K"], "operação na chave"),
            "I": det("a convenção da Mathlib (projeção) não é o valor matemático: enunciado que dependa dela exige condição lateral explícita",
                     regra or "convenção x/0 = 0, log 0 = 0, √x = 0 para x ≤ 0 da Mathlib"),
            "E": det(t["classico"], "fato clássico; a projeção é convenção (" + (t["mathlib"] if mapa == "mathlib_valor_lixo" else "IEEE-754 " + t["ieee754"]) + ")"),
        }
    v = {"lei": LEI, "classe_da_lacuna": "valor_convencional",
         "natureza": natureza,
         "projecao_escalar": {"caminho": onde, "valor": projecao_texto(valor)}}
    v.update(comp)
    if t is not None:
        v["convencoes"] = {"mathlib": t["mathlib"], "ieee754": t["ieee754"]}
    v["origem"] = f"{arquivo} grava {projecao_texto(valor)} em {onde} ({mapa}); a fonte lista '{expr}' em divergem"
    v["condicao_de_resolucao"] = "usar o limite ou a extensão com a condição lateral explícita, nunca a convenção"
    return v


def convencionais(x):
    """Mapas de valores convencionais e as chaves que a própria fonte declara divergentes."""
    div = x.get("divergem")
    if not (isinstance(div, list) and all(isinstance(e, str) for e in div)):
        return {}
    return {m: [e for e in x[m] if e in div] for m in MAPAS_CONVENCIONAIS if isinstance(x.get(m), dict)}


def _transforma(x, arquivo, partes, raiz):
    if isinstance(x, list):
        return [_transforma(v, arquivo, partes + [i], raiz) for i, v in enumerate(x)]
    if not isinstance(x, dict):
        return x
    originais = set(x)
    out = {}
    for k, v in x.items():
        if (k.endswith(SUF) and eh_vetor(v)) or (k.endswith(SUF_LISTA) and eh_mapa_de_vetores(v)):
            continue  # refeito abaixo a partir da projeção atual
        out[k] = _transforma(v, arquivo, partes + [k], raiz)
        if k in CHAVES_EXCLUIDAS:
            continue
        if lacuna(v):
            nome = k + SUF if (k + SUF) not in originais or eh_vetor(x.get(k + SUF)) else k + "__vetor_estrutural"
            out[nome] = vetor(arquivo, partes + [k], k, v, x, raiz)
        elif isinstance(v, list) and not vocabulario(k):
            itens = {str(i): vetor(arquivo, partes + [k, i], k, e, x, raiz) for i, e in enumerate(v) if lacuna(e)}
            if itens:
                nome = (k + SUF_LISTA if (k + SUF_LISTA) not in originais or eh_mapa_de_vetores(x.get(k + SUF_LISTA))
                        else k + "__vetores_estruturais")
                out[nome] = itens
        elif k in convencionais(x) and convencionais(x)[k]:
            out[k + SUF_LISTA] = {e: vetor_convencional(arquivo, partes + [k, e], k, e, v[e], x)
                                  for e in convencionais(x)[k]}
    return out


def vetorizar(doc, arquivo, prefixo=()):
    """Devolve uma cópia de `doc` com o vetor ao lado de cada lacuna (vetores antigos refeitos)."""
    return _transforma(doc, arquivo, list(prefixo), doc)


def remover_vetores(x):
    if isinstance(x, list):
        return [remover_vetores(v) for v in x]
    if not isinstance(x, dict):
        return x
    return {k: remover_vetores(v) for k, v in x.items()
            if not ((k.endswith(SUF) and eh_vetor(v)) or (k.endswith(SUF_LISTA) and eh_mapa_de_vetores(v))
                    or (k.endswith("__vetor_estrutural") and eh_vetor(v))
                    or (k.endswith("__vetores_estruturais") and eh_mapa_de_vetores(v)))}


def _tem_null(x):
    if x is None:
        return True
    if isinstance(x, dict):
        return any(_tem_null(v) for v in x.values())
    if isinstance(x, list):
        return any(_tem_null(v) for v in x)
    return False


def verificar(doc, arquivo="<doc>", prefixo=()):
    """Problemas: lacuna sem vetor, vetor incompleto, vetor com null, vetor desvinculado da projeção."""
    problemas = []

    def checa_vetor(vv, onde, valor):
        if not eh_vetor(vv):
            problemas.append(f"{arquivo}{onde}: lacuna {projecao_texto(valor)} sem vetor")
            return
        falta = [c for c in COMPONENTES if c not in vv]
        if falta:
            problemas.append(f"{arquivo}{onde}: vetor sem {','.join(falta)}")
        if _tem_null(vv):
            problemas.append(f"{arquivo}{onde}: vetor contém null")
        pe = vv.get("projecao_escalar", {})
        if pe.get("caminho") != onde or pe.get("valor") != projecao_texto(valor):
            problemas.append(f"{arquivo}{onde}: vetor desvinculado da projeção atual")

    def anda(x, partes):
        if isinstance(x, list):
            for i, v in enumerate(x):
                anda(v, partes + [i])
            return
        if not isinstance(x, dict):
            return
        for k, v in x.items():
            if eh_vetor(v) or eh_mapa_de_vetores(v):
                continue
            onde = ponteiro(partes + [k])
            if k not in CHAVES_EXCLUIDAS and lacuna(v):
                checa_vetor(x.get(k + SUF, x.get(k + "__vetor_estrutural")), onde, v)
            elif k not in CHAVES_EXCLUIDAS and isinstance(v, list) and not vocabulario(k):
                mapa = x.get(k + SUF_LISTA, x.get(k + "__vetores_estruturais", {}))
                for i, e in enumerate(v):
                    if lacuna(e):
                        checa_vetor(mapa.get(str(i)) if isinstance(mapa, dict) else None,
                                    ponteiro(partes + [k, i]), e)
            elif convencionais(x).get(k):
                mapa = x.get(k + SUF_LISTA, {})
                for e in convencionais(x)[k]:
                    checa_vetor(mapa.get(e) if isinstance(mapa, dict) else None, ponteiro(partes + [k, e]), v[e])
            anda(v, partes + [k])
        for k, v in x.items():
            base = None
            if k.endswith(SUF) and eh_vetor(v):
                base = k[:-len(SUF)]
            elif k.endswith("__vetor_estrutural") and eh_vetor(v):
                base = k[:-len("__vetor_estrutural")]
            if base is not None and not lacuna(x.get(base, "")):
                problemas.append(f"{arquivo}{ponteiro(partes + [k])}: vetor sem lacuna correspondente")

    anda(doc, list(prefixo))
    return problemas


# ---------- arquivos: preserva o estilo de serialização de cada um ----------

def estilo(raw, doc):
    for ind_ in (1, 2, 4, None, 0, 3, "\t"):
        for ea in (False, True):
            for seps in (None, (",", ":"), (", ", ": ")):
                try:
                    s = json.dumps(doc, ensure_ascii=ea, indent=ind_, separators=seps)
                except (TypeError, ValueError):
                    continue
                for nl in ("", "\n"):
                    if s + nl == raw:
                        return {"indent": ind_, "ensure_ascii": ea, "separators": seps, "nl": nl}
    return None


def ler(caminho):
    raw = open(caminho, encoding="utf-8").read()
    doc = json.loads(raw)
    est = estilo(raw, doc) or {"indent": 2, "ensure_ascii": False, "separators": None,
                               "nl": "\n" if raw.endswith("\n") else "", "reformatado": True}
    return doc, est


def gravar(caminho, doc, est):
    s = json.dumps(doc, ensure_ascii=est["ensure_ascii"], indent=est["indent"], separators=est["separators"])
    with open(caminho, "w", encoding="utf-8") as f:
        f.write(s + est["nl"])


def rel(caminho):
    return os.path.relpath(os.path.abspath(caminho), RAIZ)


def arquivos_do_escopo():
    return [os.path.join(RAIZ, a) for a in json.load(open(ESCOPO, encoding="utf-8"))["arquivos"]]


FIXADOS = os.path.join(RAIZ, "registro", "vetores_fixados")


def caminho_lateral(nome):
    return os.path.join(FIXADOS, nome)


def sha256_arquivo(caminho):
    import hashlib
    return hashlib.sha256(open(caminho, "rb").read()).hexdigest()


def lateral(doc, nome, sha, fixado_por):
    vetores = {v["projecao_escalar"]["caminho"]: v for v in verificar_contagem(vetorizar(remover_vetores(doc), nome))}
    return {"lei": LEI, "arquivo": nome, "sha256_fixado": sha, "fixado_por": fixado_por,
            "motivo": "o sha256 deste arquivo está gravado nos arquivos de fixado_por; o conteúdo não é alterado "
                      "e cada lacuna tem o vetor aqui, vinculado pelo ponteiro JSON da projeção",
            "vetores": vetores}


def verificar_lateral(caminho, nome, fixado_por):
    problemas = []
    lat = caminho_lateral(nome)
    doc = json.load(open(caminho, encoding="utf-8"))
    if not os.path.exists(lat):
        if verificar_contagem(vetorizar(remover_vetores(doc), nome)):
            return [f"{nome}: arquivo fixado com lacuna e sem vetores em {rel(lat)}"]
        return []
    side = json.load(open(lat, encoding="utf-8"))
    if side.get("sha256_fixado") != sha256_arquivo(caminho):
        problemas.append(f"{nome}: conteúdo mudou depois de fixado (sha256 diferente do registrado)")
    esperado = lateral(doc, nome, side.get("sha256_fixado"), fixado_por)["vetores"]
    obtido = side.get("vetores", {})
    if set(esperado) != set(obtido):
        problemas.append(f"{nome}: ponteiros com lacuna {len(esperado)} != vetores laterais {len(obtido)}")
    for ptr, v in obtido.items():
        falta = [c for c in COMPONENTES if c not in v]
        if falta or _tem_null(v) or not eh_vetor(v):
            problemas.append(f"{nome}{ptr}: vetor lateral incompleto ou com null")
    return problemas


# ---------- JSONL (um documento por linha): no lugar, ponteiro começa no número da linha ----------

def _estilo_linha(linha, d):
    for ea in (False, True):
        for seps in (None, (",", ":")):
            if json.dumps(d, ensure_ascii=ea, separators=seps) == linha:
                return ea, seps
    return False, None


def aplicar_jsonl(caminho, nome):
    linhas = open(caminho, encoding="utf-8").read().split("\n")
    out, n = [], 0
    for i, linha in enumerate(linhas):
        if not linha.strip():
            out.append(linha)
            continue
        d = json.loads(linha)
        ea, seps = _estilo_linha(linha, d)
        novo = vetorizar(remover_vetores(d), nome, (i,))
        n += len(verificar_contagem(novo))
        out.append(json.dumps(novo, ensure_ascii=ea, separators=seps) if novo != d else linha)
    texto = "\n".join(out)
    if texto != open(caminho, encoding="utf-8").read():
        with open(caminho, "w", encoding="utf-8") as f:
            f.write(texto)
    return n


def verificar_jsonl(caminho, nome):
    problemas = []
    for i, linha in enumerate(open(caminho, encoding="utf-8").read().split("\n")):
        if linha.strip():
            problemas += verificar(json.loads(linha), nome, (i,))
    return problemas


# ---------- YAML e CSV: o arquivo não muda; vetores em registro/vetores_laterais/ ----------

LATERAIS = os.path.join(RAIZ, "registro", "vetores_laterais")
CSV_MARCADORES = {"None", "null", "NULL", "NaN", "nan"} | MARCADORES
# Colunas que guardam nomes ou expressões (um catálogo cuja entrada é "NaN" não tem lacuna ali).
CSV_COLUNAS_NOME = {"query", "name", "nome", "id", "alias", "aliases", "token", "left", "right", "expression",
                    "expr", "expressao", "operand", "operando"}


def configuracao_de_ferramenta(nome):
    """JSON lido por ferramenta (Lake, npm, JSON Schema): não é reescrito; vetores ficam laterais."""
    base = os.path.basename(nome)
    return (base in {"lake-manifest.json", "package.json", "package-lock.json", "composer.json"}
            or base.endswith(".schema.json") or base.startswith("tsconfig") or "/.vscode/" in "/" + nome)


def workflow_github(doc):
    """`pull_request:` vazio num workflow é sintaxe do GitHub Actions, não valor ausente."""
    return isinstance(doc, dict) and "jobs" in doc and (True in doc or "on" in doc)


def vetores_de_arquivo(caminho, nome, formato):
    texto = open(caminho, encoding="utf-8").read()
    if formato == "json":
        doc = json.loads(texto)
        return {v["projecao_escalar"]["caminho"]: v for v in verificar_contagem(vetorizar(remover_vetores(doc), nome))}
    if formato == "yaml":
        import yaml
        bruto = yaml.safe_load(texto)
        if workflow_github(bruto):
            return {}
        doc = json.loads(json.dumps(bruto, default=str))
        return {v["projecao_escalar"]["caminho"]: v for v in verificar_contagem(vetorizar(doc, nome))}
    linhas = list(csv.reader(io.StringIO(texto), delimiter="\t" if formato == "tsv" else ","))
    if not linhas:
        return {}
    cab, vetores = linhas[0], {}
    raiz = {"colunas": cab}
    vazias = {}
    for r, linha in enumerate(linhas[1:]):
        reg = dict(zip(cab, linha))
        for c, cel in reg.items():
            if c not in CSV_COLUNAS_NOME and cel.strip() in CSV_MARCADORES:
                v = vetor(nome, [r, c], c, cel, reg, raiz)
                vetores[v["projecao_escalar"]["caminho"]] = v
            elif cel.strip() == "":
                vazias.setdefault(c, []).append(r)
    # Célula vazia: um vetor por coluna, com a lista exata das linhas (um vetor por célula multiplicaria o
    # mesmo conteúdo milhares de vezes nas matrizes esparsas de catálogo).
    for c, rs in vazias.items():
        exemplo = dict(zip(cab, linhas[1 + rs[0]]))
        v = vetor(nome, ["vazio", c], c, "", exemplo, raiz)
        v["projecao_escalar"] = {"caminho": ponteiro(["vazio", c]), "valor": "<célula vazia>",
                                 "coluna": c, "linhas": rs, "contagem": len(rs)}
        v["origem"] = f"{nome} deixa vazia a coluna '{c}' em {len(rs)} linha(s) de dados (contadas a partir de 0)"
        status = next((k for k in ("status", "estado", "state", "classificacao_final", "natureza_resultado")
                       if k in cab and k != c), None)
        ctx = {"colunas": cab[:16]}
        if status:
            dist = {}
            for r in rs:
                val = dict(zip(cab, linhas[1 + r])).get(status, "")
                dist[val or "<vazio>"] = dist.get(val or "<vazio>", 0) + 1
            ctx[f"{status}_nas_linhas"] = dict(sorted(dist.items(), key=lambda kv: -kv[1])[:20])
        v["contexto_na_fonte"] = ctx
        vetores[v["projecao_escalar"]["caminho"]] = v
    return vetores


def aplicar_lateral(caminho, nome, formato):
    vet = vetores_de_arquivo(caminho, nome, formato)
    lat = os.path.join(LATERAIS, nome + ".json")
    if not vet:
        if os.path.exists(lat):
            os.remove(lat)
        return 0
    side = {"lei": LEI, "arquivo": nome, "formato": formato, "sha256": sha256_arquivo(caminho),
            "motivo": "formato sem lugar para o vetor ao lado do valor sem reescrever o arquivo; cada lacuna "
                      "tem o vetor aqui, vinculado pelo ponteiro (YAML: caminho do documento; CSV: /linha/coluna, "
                      "linha de dados contada a partir de 0; células vazias: /vazio/coluna com a lista exata de linhas)",
            "vetores": vet}
    os.makedirs(os.path.dirname(lat), exist_ok=True)
    with open(lat, "w", encoding="utf-8") as f:
        f.write(json.dumps(side, ensure_ascii=False, indent=1) + "\n")
    return len(vet)


def verificar_lateral_formato(caminho, nome, formato):
    lat = os.path.join(LATERAIS, nome + ".json")
    esperado = vetores_de_arquivo(caminho, nome, formato)
    if not os.path.exists(lat):
        return [f"{nome}: lacunas sem vetores laterais"] if esperado else []
    side = json.load(open(lat, encoding="utf-8"))
    problemas = []
    if side.get("sha256") != sha256_arquivo(caminho):
        problemas.append(f"{nome}: arquivo mudou depois dos vetores laterais (sha256)")
    if set(side.get("vetores", {})) != set(esperado):
        problemas.append(f"{nome}: ponteiros com lacuna {len(esperado)} != vetores laterais {len(side.get('vetores', {}))}")
    for ptr, v in side.get("vetores", {}).items():
        if [c for c in COMPONENTES if c not in v] or _tem_null(v) or not eh_vetor(v):
            problemas.append(f"{nome}{ptr}: vetor lateral incompleto ou com null")
    return problemas


def main(argv):
    if len(argv) < 2 or argv[1] not in ("aplicar", "verificar", "remover"):
        print(__doc__)
        return 2
    acao, alvos = argv[1], argv[2:]
    fixados, jsonl, laterais = {}, [], {}
    if alvos == ["--escopo"] or not alvos:
        alvos = arquivos_do_escopo()
        esc = json.load(open(ESCOPO, encoding="utf-8"))
        fixados, jsonl, laterais = esc.get("fixados", {}), esc.get("jsonl", []), esc.get("laterais", {})
    else:
        # Arquivo dado explicitamente segue a mesma proteção do escopo: fixado (sha256 gravado em outro
        # arquivo) e lateral (configuração, YAML, CSV) nunca são reescritos, só ganham vetores laterais.
        esc = json.load(open(ESCOPO, encoding="utf-8")) if os.path.exists(ESCOPO) else {}
        nomes = [rel(a) for a in alvos]
        fixados = {n: esc.get("fixados", {})[n] for n in nomes if n in esc.get("fixados", {})}
        laterais = {n: esc.get("laterais", {})[n] for n in nomes if n in esc.get("laterais", {})}
        for n in nomes:
            if n in fixados or n in laterais or n.endswith(".jsonl"):
                continue
            base = os.path.basename(n)
            if n.endswith((".yaml", ".yml", ".csv", ".tsv")) or configuracao_de_ferramenta(n):
                laterais[n] = ("yaml" if n.endswith((".yaml", ".yml")) else "csv" if n.endswith(".csv")
                               else "tsv" if n.endswith(".tsv") else "json")
            elif base == "SHA256SUMS" or base.endswith(".sha256"):
                print(f"recusado: {n} é manifesto de integridade")
                return 2
        jsonl = [n for n in nomes if n.endswith(".jsonl")]
        alvos = [os.path.join(RAIZ, n) for n in nomes
                 if not n.endswith(".jsonl") and n not in fixados and n not in laterais]
    total_vetores, problemas, reformatados = 0, [], []
    for nome in jsonl:
        caminho = os.path.join(RAIZ, nome)
        if acao == "verificar":
            problemas += verificar_jsonl(caminho, nome)
        elif acao == "aplicar":
            total_vetores += aplicar_jsonl(caminho, nome)
    for nome, formato in sorted(laterais.items()):
        caminho = os.path.join(RAIZ, nome)
        if acao == "verificar":
            problemas += verificar_lateral_formato(caminho, nome, formato)
        elif acao == "aplicar":
            total_vetores += aplicar_lateral(caminho, nome, formato)
    for nome, por in sorted(fixados.items()):
        caminho = os.path.join(RAIZ, nome)
        if acao == "verificar":
            problemas += verificar_lateral(caminho, nome, por)
        elif acao == "aplicar":
            lat = caminho_lateral(nome)
            side = lateral(json.load(open(caminho, encoding="utf-8")), nome, sha256_arquivo(caminho), por)
            if not side["vetores"]:
                if os.path.exists(lat):
                    os.remove(lat)  # sem lacuna, sem vetor lateral
                continue
            os.makedirs(os.path.dirname(lat), exist_ok=True)
            with open(lat, "w", encoding="utf-8") as f:
                f.write(json.dumps(side, ensure_ascii=False, indent=1) + "\n")
            total_vetores += len(side["vetores"])
    for caminho in alvos:
        doc, est = ler(caminho)
        nome = rel(caminho)
        if acao == "verificar":
            problemas += verificar(doc, nome)
            continue
        novo = remover_vetores(doc) if acao == "remover" else vetorizar(remover_vetores(doc), nome)
        if novo != doc:
            gravar(caminho, novo, est)
            if est.get("reformatado"):
                reformatados.append(nome)
        if acao == "aplicar":
            total_vetores += len(verificar_contagem(novo))
    if acao == "verificar":
        for p in problemas[:200]:
            print(p)
        print(f"{len(problemas)} problema(s) em {len(alvos)} arquivo(s), {len(fixados)} fixado(s), "
              f"{len(jsonl)} JSONL e {len(laterais)} lateral(is)")
        return 1 if problemas else 0
    if acao == "aplicar":
        print(f"{total_vetores} vetor(es) em {len(alvos)} arquivo(s), {len(fixados)} fixado(s), "
              f"{len(jsonl)} JSONL e {len(laterais)} lateral(is)")
    for r in reformatados:
        print(f"reformatado (estilo original não reproduzível): {r}")
    return 0


def verificar_contagem(doc):
    achados = []

    def anda(x):
        if isinstance(x, dict):
            for v in x.values():
                if eh_vetor(v):
                    achados.append(v)
                elif eh_mapa_de_vetores(v):
                    achados.extend(v.values())
                else:
                    anda(v)
        elif isinstance(x, list):
            for v in x:
                anda(v)

    anda(doc)
    return achados


if __name__ == "__main__":
    sys.exit(main(sys.argv))

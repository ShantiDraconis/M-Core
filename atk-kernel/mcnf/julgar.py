"""Juízes mecânicos de quantificadores, domínio e circularidade (mcnf/REGRAS_QDC.md).

Cada juiz devolve (valor, evidencia, motivo) com valor 0 (não), 1 (desconhecido), 2 (sim).
Regras: sem arquivo do portão -> 1. Sub-check falhou -> 0. Algum sub-check sem dados -> 1.
Só há 2 se TODOS os sub-checks passam; a evidência registra arquivo e nome do teorema.
Os juízes são sintáticos e conservadores: dão 0/1 com facilidade e 2 com dificuldade.
"""
import os, re

QUANT = re.compile(r"(∀|∃)\s*([^,]*?),")

def enunciado(texto, nome):
    """Texto entre `theorem <nome>` e o primeiro `:=` de topo."""
    curto = nome.rsplit(".", 1)[-1]
    m = re.search(r"\b(theorem|lemma|def)\s+" + re.escape(curto) + r"\b", texto)
    if not m:
        return None
    resto = texto[m.end():]
    k = resto.find(":=")
    return resto[:k] if k >= 0 else None

def _binder_tipado(b):
    """`(x : T)`, `x : T`, `⦃x : T⦄` ou `x y : T` -> tipado. `x`, `ε > 0`, `x ∈ S` -> não."""
    b = b.strip()
    return ":" in re.sub(r":=", "", b) or b.startswith(("(", "{", "[", "⦃"))

def juiz_quantificadores(texto, nome, assinatura_oficial=None):
    if texto is None:
        return 1, None, "sem arquivo do portão"
    en = enunciado(texto, nome)
    if en is None:
        return 0, nome, "teorema do portão não encontrado no arquivo"
    falhas = []
    seq = []
    for q, b in QUANT.findall(en):
        seq.append("A" if q == "∀" else "E")
        if not _binder_tipado(b):
            falhas.append(f"1.1/1.2/1.3: binder sem tipo explícito em `{q} {b.strip()}`")
    if re.search(r"\bautoImplicit\b", texto):
        falhas.append("1.1: autoImplicit ligado")
    if falhas:
        return 0, nome, "; ".join(falhas)
    if assinatura_oficial is None:
        return 1, nome, "1.4 sem dados: terminal_gates.json não traz `quantifier_signature`"
    if "".join(seq) != assinatura_oficial:
        return 0, nome, f"1.4: assinatura {''.join(seq)} difere da oficial {assinatura_oficial}"
    return 2, nome, "1.1–1.4 ok (1.5: definições referenciadas não são expandidas por este juiz)"

def juiz_dominio(texto, nome, tipos_oficiais=None):
    if texto is None:
        return 1, None, "sem arquivo do portão"
    en = enunciado(texto, nome)
    if en is None:
        return 0, nome, "teorema do portão não encontrado no arquivo"
    falhas = []
    if re.search(r"\(\s*[a-zA-Zε-ω_][\w']*\s*\)", en) or re.search(r":\s*_(\s|\)|,)", en):
        falhas.append("2.1: binder sem tipo ou com `_`")
    for q, b in QUANT.findall(en):
        if not _binder_tipado(b):
            falhas.append(f"2.1: binder sem tipo em `{q} {b.strip()}`")
    if re.search(r":\s*Prop\b", en):
        falhas.append("2.4: domínio Prop sem especificação")
    if falhas:
        return 0, nome, "; ".join(falhas)
    if tipos_oficiais is None:
        return 1, nome, "2.3 sem dados: terminal_gates.json não traz `domain_types`"
    usados = set(re.findall(r":\s*(ℕ|ℝ|ℂ|ℤ|ℚ|Nat|Real|Complex|Int)\b", en))
    if not usados <= set(tipos_oficiais):
        return 0, nome, f"2.3: tipos {sorted(usados)} fora dos oficiais {sorted(tipos_oficiais)}"
    return 2, nome, "2.1–2.4 ok"

def grafo_imports(raiz):
    """módulo -> imports internos (ATK.*), lendo ATK/*.lean recursivamente."""
    g = {}
    base = os.path.join(raiz, "ATK")
    for d, _, fs in os.walk(base):
        for f in fs:
            if f.endswith(".lean"):
                mod = os.path.relpath(os.path.join(d, f), raiz)[:-5].replace(os.sep, ".")
                imps = re.findall(r"^import\s+(ATK[\w.]*)", open(os.path.join(d, f), encoding="utf-8").read(), re.M)
                g[mod] = imps
    return g

def ciclo(g):
    cor, pilha = {}, []
    def dfs(u):
        cor[u] = 1; pilha.append(u)
        for v in g.get(u, []):
            if cor.get(v) == 1:
                return pilha[pilha.index(v):] + [v]
            if cor.get(v) is None and v in g:
                r = dfs(v)
                if r: return r
        pilha.pop(); cor[u] = 2
        return None
    for u in list(g):
        if cor.get(u) is None:
            r = dfs(u)
            if r: return r
    return None

def juiz_circularidade(texto, nome, g, modulo, enunciado_oficial_nome=None):
    if texto is None:
        return 1, None, "sem arquivo do portão: grafo da linha não pode ser construído"
    c = ciclo(g)
    if c:
        return 0, nome, "3.2: ciclo de imports " + " -> ".join(c)
    curto = nome.rsplit(".", 1)[-1]
    m = re.search(r"\b(theorem|lemma)\s+" + re.escape(curto) + r"\b.*", texto, re.S)
    corpo = m.group(0).split(":=", 1)[1] if m and ":=" in m.group(0) else ""
    if re.search(r"\b" + re.escape(curto) + r"\b", corpo):
        return 0, nome, "3.5: o teorema aparece no próprio corpo"
    if enunciado_oficial_nome and re.search(re.escape(enunciado_oficial_nome), corpo):
        return 0, nome, f"3.3: a prova usa o enunciado oficial `{enunciado_oficial_nome}` como dependência"
    if modulo not in g:
        return 1, nome, "módulo do portão fora do grafo de imports"
    return 2, nome, "3.2 grafo de imports acíclico; 3.3/3.5 ok (3.4 exige o módulo da ligação)"

def juiz_ponte_B2(tsv, nome_ponte):
    """Regra 4 (Beal): ponte B2 como teorema separado, OK, só axiomas padrão."""
    PADRAO = {"propext", "Classical.choice", "Quot.sound"}
    if not nome_ponte or nome_ponte not in tsv:
        return 1, None, "4.1/4.2: ponte B2 não está no TSV"
    st, ax = tsv[nome_ponte]
    if st != "OK" or not ax <= PADRAO:
        return 0, nome_ponte, "4.2: ponte no TSV sem OK ou com axioma fora do padrão"
    return 2, nome_ponte, "4.1/4.2 ok (4.3/4.4 exigem leitura do enunciado de Beal)"

def declarar_certificado(vet, tsv_ok, arquivo, auditor_recalculou, json_editado_a_mao, condicional):
    """Regra única de declaração. Devolve (declara, causas)."""
    causas = []
    if condicional: causas.append("só há certificado condicional")
    if any(v != 2 for v in vet.values()): causas.append("distância > 0: " + ", ".join(k for k, v in vet.items() if v != 2))
    if not arquivo: causas.append("arquivo do portão não existe")
    if not tsv_ok: causas.append("teorema do portão ausente/sem OK no TSV")
    if not auditor_recalculou: causas.append("auditor não recalculou (status_calculado.py --rodar)")
    if json_editado_a_mao: causas.append("JSON editado à mão")
    return (not causas), causas

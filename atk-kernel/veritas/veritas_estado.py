#!/usr/bin/env python3
"""Veritas: estado vetorial calculado (não digitado) de cada hipótese.

Cada item recebe um vetor (pro, contra) em pontos percentuais, calculado a partir das
evidências registradas e da tabela de regras. O relatório sai como
verdadeiro % / falso % / coexistente (erro) % / nada %, que sempre somam 100
(ver Veritas.lean, seção 6: soma_100, reconstroi, v_ou_f_zero).

Regras de cálculo (as mesmas da lógica provada em Veritas.lean):
  * várias evidências do mesmo lado se acumulam por ⊕ (máximo);
  * uma cadeia que só fecha com todas as peças usa ∧ (mín. do pró, máx. do contra);
  * o booleano só aparece nos vetores puros (100, 0) e (0, 100).

O percentual mede CERTIFICAÇÃO, não probabilidade de ser verdade. Só prova no kernel com
registro de compilação dá 100. Nada aqui remove hipótese: uma hipótese sai quando há prova.

Uso:
  python3 veritas/veritas_estado.py --raiz . [--hipoteses veritas/hipoteses.json]
      [--regras veritas/regras.json] [--obrigacoes caminho/obligations.json]
      [--portoes caminho/terminal_gates.json] [--saida veritas/ESTADO.md]
"""
import argparse
import json
import os
import re
import sys

# --------------------------------------------------------------------------- lógica

def rel(pro, contra):
    """(verdadeiro, falso, coexistente, nada) em %, como Ev100.relatorio."""
    for x in (pro, contra):
        if not (0 <= x <= 100):
            raise ValueError(f"grau fora de [0,100]: {x}")
    c = min(pro, contra)
    return (pro - c, contra - c, c, 100 - max(pro, contra))


def classe(pro, contra):
    if (pro, contra) == (100, 0):
        return "VERDADEIRO (booleano)"
    if (pro, contra) == (0, 100):
        return "FALSO (booleano)"
    if pro > contra:
        return "verdadeiro parcial"
    if contra > pro:
        return "falso parcial"
    if pro == 0:
        return "nada"
    return "coexistente" if pro == 100 else "coexistente parcial"


def conj(vetores):
    """∧ de Belnap: mín. do pró, máx. do contra (vazio = (100, 0))."""
    if not vetores:
        return (100, 0)
    return (min(v[0] for v in vetores), max(v[1] for v in vetores))

# --------------------------------------------------------------------------- Lean

DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|partial)[ \t]+)*"
    r"(theorem|lemma|axiom|def|abbrev|structure|instance|inductive|class|example|opaque)\b[ \t]*([^\s:(\[{]*)",
    re.M)


def sem_comentarios(src):
    out, i, n, prof = [], 0, len(src), 0
    while i < n:
        if src.startswith("/-", i):
            prof += 1
            i += 2
            continue
        if prof and src.startswith("-/", i):
            prof -= 1
            i += 2
            continue
        if prof:
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(" " * (j + 1 - i))
            i = j + 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def varrer_lean(raiz):
    itens = []
    for base, dirs, files in os.walk(raiz):
        dirs[:] = [d for d in dirs if d not in (".git", ".lake", "lake-packages", "node_modules")]
        for f in files:
            if not f.endswith(".lean"):
                continue
            caminho = os.path.join(base, f)
            rel_path = os.path.relpath(caminho, raiz)
            try:
                src = sem_comentarios(open(caminho, encoding="utf-8", errors="replace").read())
            except OSError:
                continue
            marcas = [(m.start(), m.group(1), m.group(2)) for m in DECL.finditer(src)]
            for k, (ini, tipo, nome) in enumerate(marcas):
                fim = marcas[k + 1][0] if k + 1 < len(marcas) else len(src)
                corpo = src[ini:fim]
                linha = src.count("\n", 0, ini) + 1
                if tipo == "axiom":
                    itens.append({"arquivo": rel_path, "nome": nome, "tipo": "axiom", "linha": linha})
                elif re.search(r"\b(sorry|admit)\b", corpo):
                    itens.append({"arquivo": rel_path, "nome": nome or "(anônimo)",
                                  "tipo": tipo + "+sorry", "linha": linha})
    return itens

# --------------------------------------------------------------------------- cálculo

def vetor_de(item, regras):
    graus = regras["evidencias"]
    pro, contra = 0, 0
    for ev in item.get("evidencias", []):
        t = ev["tipo"]
        if t not in graus:
            raise KeyError(f"{item.get('id')}: tipo de evidência sem regra: {t}")
        g = graus[t]["grau"]
        if ev["lado"] == "pro":
            pro = max(pro, g)
        elif ev["lado"] == "contra":
            contra = max(contra, g)
        else:
            raise ValueError(f"{item.get('id')}: lado inválido {ev['lado']}")
    return pro, contra


def chave(arquivo, nome):
    return f"{arquivo}::{nome}"


def calcular(args):
    regras = json.load(open(args.regras, encoding="utf-8"))
    hip = {"itens": []}
    if args.hipoteses and os.path.exists(args.hipoteses):
        hip = json.load(open(args.hipoteses, encoding="utf-8"))
    itens = []
    vistos = set()
    for it in hip.get("itens", []):
        it = dict(it)
        it["pro"], it["contra"] = vetor_de(it, regras)
        it["origem"] = "registro"
        for loc in it.get("locais", []):
            vistos.add(chave(loc["arquivo"], loc["nome"]))
        itens.append(it)
    # varredura: tudo que é axiom/sorry e não tem registro entra como nada (0, 0)
    for v in varrer_lean(args.raiz):
        k = chave(v["arquivo"], v["nome"])
        if k in vistos:
            continue
        itens.append({"id": k, "tipo": v["tipo"], "enunciado": "(sem registro de evidência)",
                      "locais": [{"arquivo": v["arquivo"], "nome": v["nome"], "linha": v["linha"]}],
                      "evidencias": [], "pro": 0, "contra": 0, "origem": "varredura"})
    # obrigações do M-Core
    linhas = []
    if args.obrigacoes:
        ob = json.load(open(args.obrigacoes, encoding="utf-8"))
        st = regras["status_obrigacoes"]
        por_id = {}
        for o in ob["obligations"]:
            if o["status"] not in st:
                raise KeyError(f"status sem regra: {o['status']}")
            pro, contra = st[o["status"]]
            it = {"id": o["id"], "tipo": f"obrigação {o['kind']}", "problema": o["problem"],
                  "enunciado": o.get("lean", ""), "status_registro": o["status"],
                  "pro": pro, "contra": contra, "origem": "obligations.json"}
            por_id[o["id"]] = it
            itens.append(it)
        if args.portoes:
            pt = json.load(open(args.portoes, encoding="utf-8"))
            for ln in pt.get("lines", []):
                pecas = list(ln.get("bridges") or []) + list(ln.get("obligations") or [])
                if ln.get("linking"):
                    pecas += ln["linking"] if isinstance(ln["linking"], list) else [ln["linking"]]
                vs = [(por_id[p]["pro"], por_id[p]["contra"]) for p in pecas if p in por_id]
                faltam = [p for p in pecas if p not in por_id]
                pro, contra = conj(vs)
                linhas.append({"id": ln["id"], "problema": ln.get("problem", ""), "pecas": pecas,
                               "faltam_no_registro": faltam, "pro": pro, "contra": contra,
                               "enunciado": ln.get("statement", "")})
    # mesmo id no registro e em hipoteses.json: as evidências se acumulam por ⊕ (máximo)
    por_id_geral = {}
    unidos = []
    for it in itens:
        k = it["id"]
        if k in por_id_geral:
            a = por_id_geral[k]
            a["pro"], a["contra"] = max(a["pro"], it["pro"]), max(a["contra"], it["contra"])
            a["evidencias"] = a.get("evidencias", []) + it.get("evidencias", [])
            for campo in ("cota", "remocao", "locais", "enunciado"):
                if it.get(campo) and not a.get(campo):
                    a[campo] = it[campo]
            a["origem"] = a["origem"] + " ⊕ " + it["origem"]
        else:
            por_id_geral[k] = it
            unidos.append(it)
    itens = unidos
    # cadeias: "depende_de" fecha por ∧ (o item só vale se as peças valem)
    feito = {}
    def resolver(k, pilha=()):
        if k in feito:
            return feito[k]
        if k in pilha:
            raise ValueError(f"ciclo em depende_de: {' → '.join(pilha + (k,))}")
        it = por_id_geral.get(k)
        if it is None:
            raise KeyError(f"depende_de aponta para id inexistente: {k}")
        deps = it.get("depende_de", [])
        if deps:
            proprio = (it["pro"], it["contra"])
            it["pro_proprio"], it["contra_proprio"] = proprio
            it["pro"], it["contra"] = conj([proprio] + [resolver(d, pilha + (k,)) for d in deps])
        feito[k] = (it["pro"], it["contra"])
        return feito[k]
    for it in itens:
        resolver(it["id"])
    if linhas:
        for ln in linhas:
            vs = [(por_id_geral[p]["pro"], por_id_geral[p]["contra"]) for p in ln["pecas"] if p in por_id_geral]
            ln["pro"], ln["contra"] = conj(vs)
    # estado da teoria por arquivo: inconsistência explícita = coexistente
    teorias = {}
    for it in itens:
        for ev in it.get("evidencias", []):
            if ev["tipo"].startswith("inconsistencia"):
                g = regras["evidencias"][ev["tipo"]]["grau"]
                for loc in it.get("locais", []):
                    teorias[loc["arquivo"]] = max(teorias.get(loc["arquivo"], 0), g)
    return regras, hip, itens, linhas, teorias


def fmt(v):
    a, b, c, d = rel(*v)
    return f"{a} | {b} | {c} | {d}"


def escrever(args, regras, hip, itens, linhas, teorias):
    L = []
    L.append(f"# Estado Veritas — {hip.get('repositorio', os.path.basename(os.path.abspath(args.raiz)))}\n")
    L.append("Calculado por `veritas/veritas_estado.py` a partir de `veritas/hipoteses.json`, "
             "`veritas/regras.json` e da varredura dos arquivos `.lean`. **Não edite à mão: rode o script.**\n")
    L.append("Cada linha é um vetor (pró, contra) em %. V = verdadeiro, F = falso, C = coexistente (erro), "
             "N = nada (falta de evidência); V + F + C + N = 100. O percentual mede **certificação**, não "
             "probabilidade de ser verdade: só prova no kernel com registro de compilação dá 100. "
             "Nada aqui remove hipótese; uma hipótese só sai quando há prova.\n")
    if hip.get("nota"):
        L.append(hip["nota"] + "\n")
    tot = {"VERDADEIRO (booleano)": 0, "FALSO (booleano)": 0}
    por_classe = {}
    for it in itens:
        k = classe(it["pro"], it["contra"])
        por_classe[k] = por_classe.get(k, 0) + 1
    L.append("## Resumo\n")
    L.append(f"- itens: {len(itens)} ({sum(1 for i in itens if i['origem'] == 'varredura')} só da varredura, sem evidência registrada)")
    for k in sorted(por_classe):
        L.append(f"- {k}: {por_classe[k]}")
    if teorias:
        L.append("")
        L.append("**Teorias coexistentes (inconsistentes):** os arquivos abaixo têm axiomas dos quais se deriva "
                 "`False`. Dentro deles, todo enunciado é ao mesmo tempo provável e refutável (estado C).")
        for a, g in sorted(teorias.items()):
            L.append(f"- `{a}`: vetor ({g}, {g}) → V|F|C|N = {fmt((g, g))}")
    if linhas:
        L.append("\n## Linhas (∧ das peças)\n")
        L.append("| linha | peças | V | F | C | N | classe |")
        L.append("|---|---|---|---|---|---|---|")
        for ln in linhas:
            p = ", ".join(ln["pecas"]) + (f" (fora do registro: {', '.join(ln['faltam_no_registro'])})" if ln["faltam_no_registro"] else "")
            L.append(f"| {ln['id']} | {p} | {fmt((ln['pro'], ln['contra']))} | {classe(ln['pro'], ln['contra'])} |")
    L.append("\n## Itens\n")
    L.append("| id | tipo | V | F | C | N | classe | cota / forma corrigida | remoção |")
    L.append("|---|---|---|---|---|---|---|---|---|")
    def esc(s):
        return str(s or "").replace("|", "\\|").replace("\n", " ")
    for it in itens:
        L.append(f"| `{esc(it['id'])}` | {esc(it.get('tipo'))} | {fmt((it['pro'], it['contra']))} | "
                 f"{classe(it['pro'], it['contra'])} | {esc(it.get('cota'))} | {esc(it.get('remocao'))} |")
    L.append("\n## Evidências\n")
    for it in itens:
        if not it.get("evidencias") and not it.get("depende_de"):
            continue
        locs = "; ".join(f"`{l['arquivo']}` `{l['nome']}`" for l in it.get("locais", []))
        L.append(f"### `{it['id']}`\n")
        if locs:
            L.append(f"Local: {locs}\n")
        if it.get("enunciado"):
            L.append(f"Enunciado: {it['enunciado']}\n")
        if it.get("depende_de"):
            L.append(f"Depende de (∧): {', '.join('`' + d + '`' for d in it['depende_de'])}; "
                     f"vetor próprio ({it['pro_proprio']}, {it['contra_proprio']}) → vetor da cadeia ({it['pro']}, {it['contra']})\n")
        for ev in it["evidencias"]:
            g = regras["evidencias"][ev["tipo"]]["grau"]
            L.append(f"- {ev['lado']} {g} ({ev['tipo']}): {ev.get('nota', '')}")
        L.append("")
    L.append("## Regras\n")
    L.append("| evidência | grau | significado |")
    L.append("|---|---|---|")
    for t, r in regras["evidencias"].items():
        L.append(f"| `{t}` | {r['grau']} | {r['significado']} |")
    open(args.saida, "w", encoding="utf-8").write("\n".join(L) + "\n")
    js = {"itens": [{k: v for k, v in it.items()} | {"relatorio": rel(it["pro"], it["contra"]),
                                                       "classe": classe(it["pro"], it["contra"])} for it in itens],
          "linhas": [ln | {"relatorio": rel(ln["pro"], ln["contra"]), "classe": classe(ln["pro"], ln["contra"])} for ln in linhas],
          "teorias_coexistentes": teorias}
    json.dump(js, open(os.path.splitext(args.saida)[0] + ".json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)


def autoteste():
    # mesmas afirmações de Veritas.lean, seção 6
    for p in range(101):
        for c in range(101):
            v, f, co, n = rel(p, c)
            assert v + f + co + n == 100 and v + co == p and f + co == c and (v == 0 or f == 0)
    assert rel(70, 40) == (30, 0, 40, 30) and rel(100, 100) == (0, 0, 100, 0) and rel(50, 50) == (0, 0, 50, 50)
    assert conj([(100, 0), (50, 0)]) == (50, 0) and conj([(100, 0), (0, 100)]) == (0, 100)


def main():
    ap = argparse.ArgumentParser()
    aqui = os.path.dirname(os.path.abspath(__file__))
    ap.add_argument("--raiz", default=os.path.dirname(aqui))
    ap.add_argument("--hipoteses", default=os.path.join(aqui, "hipoteses.json"))
    ap.add_argument("--regras", default=os.path.join(aqui, "regras.json"))
    ap.add_argument("--obrigacoes")
    ap.add_argument("--portoes")
    ap.add_argument("--saida", default=os.path.join(aqui, "ESTADO.md"))
    args = ap.parse_args()
    autoteste()
    regras, hip, itens, linhas, teorias = calcular(args)
    escrever(args, regras, hip, itens, linhas, teorias)
    print(f"{len(itens)} itens, {len(linhas)} linhas, {len(teorias)} teorias coexistentes → {args.saida}")


if __name__ == "__main__":
    main()

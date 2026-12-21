#!/usr/bin/env python3
"""Eixos de coexistência: um por problema (7 linhas + Poincaré), todos coexistindo.

Estado global = produto dos 8 bireticulados (um vetor V/F/C/N por eixo); ¬, ∧, ∨ agem componente a componente,
então o produto é de novo um bireticulado. Os únicos operadores que acoplam eixos são as arestas cruzadas do
grafo de declarações (mcnf/grafo.py): hoje, nenhuma rota condicional cruzada formalizada.

Cada eixo tem duas camadas que NÃO se misturam no CertValid:
  * clássica: o estado do registro (kernel decide); para Poincaré, prova publicada sem formalização interna;
  * coexistência: o componente de refutação interna e a classe numérica de refutação (o comportamento exato que
    refutaria), ao lado do componente de prova; o atrito ¬x − x mede a distância ao eixo.
Cada obrigação aberta é um ponto exato (ATK/PontoExato.lean): `resolve` só devolve valor quando uma lei com prova o
resolve; aqui, uma aresta de OUTRO problema com prova de kernel cuja conclusão é o ponto e cujas premissas fecham
sem ele (sem ciclo no grafo de declarações). Sem essa aresta: não resolvido.

uso (da raiz): python3 -I atk-kernel/mcnf/eixos.py --grafo GRAFO.json
"""
import argparse
import hashlib
import json
import os
import subprocess

RAIZ = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LINHAS = ["RH", "Beal", "NS", "PNP", "Hodge", "BSD", "YM"]
POINCARE = {
    "literatura": "Perelman 2002–2003 (fluxo de Ricci com cirurgia); aceito em 2006",
    "fontes_internas": [
        {"arquivo": "pesquisa/testes/POINCARE_T2.md", "blob": "8aff210a7301f1e2e1aaa0c073a19834ca14b1e1", "conteudo": "enunciados fiéis com classes da Mathlib"},
        {"arquivo": "pesquisa/fronteira/POINCARE_frontier.md", "blob": "197ea3180eb1b0666fab827ac02c732dabe6afcb", "conteudo": "fronteira e perguntas (AK(3), Andrews–Curtis)"},
        {"arquivo": "Contaminated/NotImported/lean-MCore/Poincare.lean", "blob": "5217f23356beba769e559acd0c2654f01869e23c",
         "conteudo": "interface com `constant` (não importada; fora do kernel)"}],
}


def blob(caminho):
    d = open(caminho, "rb").read()
    return hashlib.sha1(b"blob %d\0" % len(d) + d).hexdigest()


def caminho_fonte(caminho):
    """Caminho do arquivo dado em --grafo, relativo à raiz do repositório git que o contém (esta árvore ou outra)."""
    absoluto = os.path.abspath(caminho)
    raiz = RAIZ
    if os.path.relpath(absoluto, RAIZ).startswith(".."):
        r = subprocess.run(["git", "-C", os.path.dirname(absoluto), "rev-parse", "--show-toplevel"],
                           capture_output=True, text=True)
        raiz = r.stdout.strip() if r.returncode == 0 and r.stdout.strip() else os.path.dirname(absoluto)
    return os.path.relpath(absoluto, raiz)


def vetor(pro, contra):
    c = min(pro, contra)
    return {"verdadeiro": pro - c, "falso": contra - c, "coexistente": c, "nada": 100 - max(pro, contra)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--grafo", required=True)
    a = ap.parse_args()
    est = json.load(open(os.path.join(RAIZ, "registro/GLOBAL_STATE.json"), encoding="utf-8"))
    g = json.load(open(a.grafo, encoding="utf-8"))
    m = g["matriz_7x7"]
    eixos = {}
    for l in LINHAS:
        x = est["linhas"][l]
        prods = [i for i in x["pecas"] if est["obrigacoes"][i]["papel"] == "produtor"]
        ref = list({(r["repo"], r["ramo"], r["arquivo"], r["declaracao"]): r
                    for i in prods for r in est["obrigacoes"][i]["tentativa_refutacao"]}.values())
        ref_kernel = [r for r in ref if r.get("verificado_pelo_kernel")]
        pro = x["vetor_logico"]["verdadeiro"] + x["vetor_logico"]["coexistente"]
        contra = 100 if ref_kernel else 0
        entram = {o: m[o][l]["arestas"] for o in LINHAS if o != l and m[o][l]["arestas"]}
        eixos[l] = {
            "camada_classica": {"estado": x["estado"], "residual": x["residual"]},
            "camada_coexistencia": {
                "vetor": vetor(pro, contra), "atrito": [contra - pro, pro - contra], "no_eixo": pro == contra,
                "refutacao_interna": {"candidatas": len(ref), "aceitas_pelo_kernel": len(ref_kernel),
                                      "portao": x["portao_refutacao"]},
                "classe_numerica_de_refutacao": {
                    "estado": "PARAMETER_UNRESOLVED",
                    "falta_definir": f"o tipo exato do objeto que refuta {l} (a testemunha de `{x['portao_refutacao']['enunciado']}`) "
                                     "como classe numérica com leis próprias, ligada a ATK/PontoExato.lean"}},
            "ponto_exato": {
                "pontos": prods, "resolve": "nao_resolvido", "estado": "PARAMETER_UNRESOLVED",
                "conexoes_que_entram": entram or "nenhuma",
                "conexoes_candidatas": [{"de": o, "estado": "a_investigar"} for o in LINHAS if o != l and o not in entram],
                "criterio": f"existe declaração com resultado de kernel cuja conclusão é o enunciado de {l}, com premissas de "
                            f"outras linhas que fecham sem {l} (nenhum ciclo no grafo de declarações)"},
        }
    poin = POINCARE
    eixos["Poincare"] = {
        "camada_classica": {"estado": "PROOF_REQUIRED", "literatura": poin["literatura"],
                            "nota": "prova publicada e aceita; sem formalização na Mathlib nem prova interna: não é CLOSED_MATH pelo kernel"},
        "camada_coexistencia": {
            "vetor": vetor(50, 0), "atrito": [-50, 50], "no_eixo": False,
            "refutacao_interna": {"candidatas": 0, "aceitas_pelo_kernel": 0,
                                  "nota": "com a prova clássica válida, uma refutação clássica implicaria inconsistência de ZFC; "
                                          "a refutação aqui vive na camada de coexistência"},
            "classe_numerica_de_refutacao": {
                "estado": "PARAMETER_UNRESOLVED",
                "falta_definir": "a classe numérica do comportamento que refutaria: uma 3-variedade fechada simplesmente conexa "
                                 "não homeomorfa a S³, como objeto com leis próprias (não encontrada nos repositórios)"}},
        "ponto_exato": {"pontos": ["Poincaré"], "resolve": "nao_resolvido", "estado": "PARAMETER_UNRESOLVED",
                        "criterio": "formalização interna com resultado de kernel do enunciado fiel de POINCARE_T2.md"},
        "fontes_internas": poin["fontes_internas"],
    }
    saida = {
        "schema": "mcore.registro.v1/eixos",
        "fontes": {"registro": {"arquivo": "registro/GLOBAL_STATE.json", "blob": blob(os.path.join(RAIZ, "registro/GLOBAL_STATE.json"))},
                   "grafo": {"arquivo": caminho_fonte(a.grafo), "blob": blob(a.grafo)},
                   "pontos_exatos": {"arquivo": "atk-kernel/ATK/PontoExato.lean",
                                     "blob": blob(os.path.join(RAIZ, "atk-kernel/ATK/PontoExato.lean"))}},
        "estado_global": "produto dos 8 bireticulados (um vetor V/F/C/N por eixo); ¬, ∧, ∨ componente a componente",
        "acoplamento": {"rotas_condicionais_cruzadas": {l: g["rotas_condicionais_cruzadas"][l]["total"] for l in LINHAS},
                        "nota": "as arestas cruzadas são os únicos operadores entre eixos; hoje nenhuma formalizada"},
        "eixos": eixos,
    }
    open(os.path.join(RAIZ, "registro/EIXOS.json"), "w", encoding="utf-8").write(json.dumps(saida, ensure_ascii=False, indent=1) + "\n")
    print({k: v["camada_coexistencia"]["vetor"] for k, v in eixos.items()})


if __name__ == "__main__":
    main()

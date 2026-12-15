#!/usr/bin/env python3
"""Agente PROVADOR (tentativa de prova, jamais veredito).

Para cada linha lista os placeholders PROVA_*/LIGACAO_* dos modelos de portão e o tipo exigido, e
tenta compilar o candidato SE houver `lake`. Sem Lean: não compila, não declara, só registra.
Escreve apenas em mcnf/plano_provador.json. NUNCA escreve em ATK/ nem em scripts/.
Um candidato só vale se o kernel o aceitar (scripts/instalar_portao.py + lake build).
"""
import json, os, re, shutil, sys
AQUI = os.path.dirname(os.path.abspath(__file__)); RAIZ = os.path.dirname(AQUI)
TPL = os.path.join(RAIZ, "terminal-templates")
LINHAS = {"RH": ["RH"], "Beal": ["Beal"], "NS": ["NS"], "PNP": ["PNP"], "Hodge": ["Hodge"],
          "BSD": ["BSDClay", "BSDRefinada"], "YM": ["YM"]}

def main():
    plano = {"lake": bool(shutil.which("lake")), "linhas": {}}
    for linha, tpls in LINHAS.items():
        itens = []
        for t in tpls:
            p = os.path.join(TPL, t + ".lean.tpl")
            if not os.path.exists(p):
                itens.append({"modelo": t, "erro": "modelo inexistente (ex.: YM sem terminal-template)"}); continue
            for i, l in enumerate(open(p, encoding="utf-8").read().split("\n"), 1):
                for ph in re.findall(r"\b(PROVA_\w+|LIGACAO_\w+)\b", l):
                    if "troque" in l or "Para instalar" in l: continue
                    itens.append({"modelo": t, "linha_no_modelo": i, "placeholder": ph, "contexto": l.strip()[:140],
                                  "tentativa": "não compilada (sem lake)" if not plano["lake"] else "não executada nesta versão"})
        plano["linhas"][linha] = itens
    json.dump(plano, open(os.path.join(AQUI, "plano_provador.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    for k, v in plano["linhas"].items():
        print(k, len([x for x in v if "placeholder" in x]), "placeholders", [x.get("placeholder") or x.get("erro") for x in v])
if __name__ == "__main__":
    sys.exit(main())

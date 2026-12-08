#!/usr/bin/env python3
"""Agente CERTIFICADOR dos agentes: atesta CONFORMIDADE (hashes + veredito do juiz). Não atesta matemática.

Só emite o atestado se o juiz passou e se o estado de cada linha, recalculado, é coerente com o kernel
(nenhuma linha Certificado sem portão no TSV). Nunca altera o status de linha, nunca toca ATK/ nem scripts/.
Calcula também o `destravamento`: o que concretamente bloqueia cada linha (isto não destrava nada sozinho).
Escreve mcnf/atestado_agentes.json.
"""
import hashlib, json, os, subprocess, sys
AQUI = os.path.dirname(os.path.abspath(__file__)); RAIZ = os.path.dirname(AQUI)
ARQS = ["mcnf/agente_mcnf.py", "mcnf/agente_provador.py", "mcnf/agente_juiz.py", "mcnf/julgar.py", "mcnf/gerar_registro.py",
        "scripts/terminal_gates.json", "audits/auditoria_axiomas.tsv"]

def sha(p): return hashlib.sha256(open(os.path.join(RAIZ, p), "rb").read()).hexdigest()

def main():
    for a in ("agente_provador.py", "agente_mcnf.py", "agente_juiz.py"):
        subprocess.run([sys.executable, "-I", os.path.join(AQUI, a)], capture_output=True, text=True, cwd=RAIZ)
    juiz = json.load(open(os.path.join(AQUI, "veredito_juiz.json"), encoding="utf-8"))
    rel = json.load(open(os.path.join(AQUI, "relatorio_agente.json"), encoding="utf-8"))
    plano = json.load(open(os.path.join(AQUI, "plano_provador.json"), encoding="utf-8"))
    coerente = all(not (l["declaracao"] == "Certificado" and not l["campos"]["Status Lean"]["portao_no_tsv"]) for l in rel["linhas"])
    ok = (not juiz["falhas"]) and coerente
    destrava = {}
    for l in rel["linhas"]:
        ph = plano["linhas"].get(l["linha"], [])
        destrava[l["linha"]] = {
            "arquivo_do_portao": l["campos"]["Arquivo"]["existe"],
            "placeholders_no_modelo": len([x for x in ph if "placeholder" in x]),
            "ligacao": l["campos"]["Ligação M-Core"]["status"], "toolchain_lean": rel["lake"],
            "exigencias_abertas": l["faltam_para_declarar"],
        }
    at = {"atestado": "AGENTES_CONFORMES_AO_CONTRATO" if ok else "NAO_ATESTADO",
          "escopo": "conformidade dos agentes; autoridade matemática é só o kernel (lake build + auditor)",
          "certifica_matematica": False, "altera_status_de_linha": False,
          "hashes_sha256": {p: sha(p) for p in ARQS}, "juiz": juiz["juiz"],
          "linhas_declaradas": {l["linha"]: l["declaracao"] for l in rel["linhas"]},
          "CLOSED_MATH": rel["CLOSED_MATH"], "FINAL_ROOT": rel["FINAL_ROOT"], "destravamento": destrava}
    json.dump(at, open(os.path.join(AQUI, "atestado_agentes.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(at["atestado"], at["linhas_declaradas"], f'CLOSED_MATH={at["CLOSED_MATH"]} FINAL_ROOT={at["FINAL_ROOT"]}')
    for k, v in destrava.items(): print(" ", k, v)
    return 0 if ok else 1
if __name__ == "__main__":
    sys.exit(main())

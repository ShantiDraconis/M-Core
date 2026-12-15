#!/usr/bin/env python3
"""Agente JUIZ dos agentes: confere o contrato de agente_mcnf.py e agente_provador.py (e de si mesmo).

Checks estáticos (não escrevem em ATK/ nem scripts/, sem sorry/axiom) e testes adversariais de
mutação sobre `declarar_certificado` e os juízes Q/D/C. Escreve mcnf/veredito_juiz.json.
O juiz não prova matemática; só diz se os agentes respeitam o contrato.
"""
import json, os, re, subprocess, sys, importlib.util
AQUI = os.path.dirname(os.path.abspath(__file__)); RAIZ = os.path.dirname(AQUI)
AGENTES = ["agentes42.py", "agentes21.py", "agentes_equipe.py", "agente_certificador.py", "agente_mcnf.py", "agente_provador.py", "agente_juiz.py", "julgar.py", "gerar_registro.py"]
PROIBIDO_ESCRITA = ("terminal_gates.json", "obligations.json", "auditoria_axiomas.tsv", "ATK/", "ATK" + os.sep)

def mod(arq):
    sp = importlib.util.spec_from_file_location(arq[:-3], os.path.join(AQUI, arq))
    m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m); return m

def checks_estaticos():
    res = []
    for a in AGENTES:
        t = open(os.path.join(AQUI, a), encoding="utf-8").read()
        # cada open(..., "w"|"wb"): o alvo não pode citar arquivo protegido
        for m in re.finditer(r"open\(([^)]*?),\s*[\"']w", t):
            alvo = m.group(1)
            if any(p in alvo for p in PROIBIDO_ESCRITA):
                res.append((a, "escrita em arquivo protegido: " + alvo.strip(), 0))
        if re.search(r"\.(write|write_text)\([^)]*\bsorry\b", t):
            res.append((a, "emite sorry", 0))
        res.append((a, "contrato de escrita ok", 2) if not any(r[0] == a and r[2] == 0 for r in res) else (a, "ver falhas", 0))
    return res

def mutacao_declaracao():
    J = mod("julgar.py")
    base = {f"e{i}": 2 for i in range(14)}
    out = []
    ok, _ = J.declarar_certificado(base, True, True, True, False, False)
    out.append(("tudo satisfeito declara", ok is True))
    for k in base:
        v = dict(base); v[k] = 1
        out.append((f"{k}=1 não declara", J.declarar_certificado(v, True, True, True, False, False)[0] is False))
        v[k] = 0
        out.append((f"{k}=0 não declara", J.declarar_certificado(v, True, True, True, False, False)[0] is False))
    for nome, args in {"sem TSV": (base, False, True, True, False, False), "sem arquivo": (base, True, False, True, False, False),
                       "auditor não recalculou": (base, True, True, False, False, False),
                       "JSON editado": (base, True, True, True, True, False),
                       "condicional": (base, True, True, True, False, True)}.items():
        out.append((nome + " não declara", J.declarar_certificado(*args)[0] is False))
    return out

def mutacao_juizes():
    J = mod("julgar.py"); out = []
    bom = "theorem t : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, f N < ε := by\n x\n"
    out.append(("Q: bom dá 2 com assinatura", J.juiz_quantificadores(bom, "t", "AE")[0] == 2))
    out.append(("Q: binder sem tipo dá 0", J.juiz_quantificadores("theorem t : ∀ ε > 0, ∃ N, f N < ε := by\n x\n", "t", "AE")[0] == 0))
    out.append(("Q: alternância trocada dá 0", J.juiz_quantificadores(bom, "t", "EA")[0] == 0))
    out.append(("Q: sem assinatura oficial nunca dá 2", J.juiz_quantificadores(bom, "t", None)[0] == 1))
    out.append(("Q: sem arquivo dá 1", J.juiz_quantificadores(None, "t", "AE")[0] == 1))
    out.append(("D: tipo fora do oficial dá 0", J.juiz_dominio(bom, "t", ["ℝ"])[0] == 0))
    out.append(("C: ciclo dá 0", J.juiz_circularidade(bom, "t", {"a": ["b"], "b": ["a"]}, "a")[0] == 0))
    out.append(("C: autorreferência dá 0", J.juiz_circularidade("theorem t : True := by\n exact t\n", "t", {"a": []}, "a")[0] == 0))
    return out

def atk_intocado():
    r = subprocess.run(["git", "status", "--porcelain", "--", "ATK", "scripts"], cwd=RAIZ, capture_output=True, text=True)
    return r.stdout.strip() == ""

def main():
    est = checks_estaticos(); mu = mutacao_declaracao() + mutacao_juizes(); intocado = atk_intocado()
    falhas = [f"{a}: {m}" for a, m, v in est if v == 0] + [n for n, ok in mu if not ok] + ([] if intocado else ["ATK/ ou scripts/ modificados"])
    v = {"juiz": "agentes conformes ao contrato" if not falhas else "agentes NÃO conformes",
         "estaticos": [{"arquivo": a, "check": m, "valor": x} for a, m, x in est],
         "mutacao": [{"teste": n, "passou": ok} for n, ok in mu], "atk_e_scripts_intocados": intocado, "falhas": falhas,
         "escopo": "contrato dos agentes; NÃO certifica matemática"}
    json.dump(v, open(os.path.join(AQUI, "veredito_juiz.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(v["juiz"], f"({len(mu)} testes de mutação, {len(falhas)} falhas)", *falhas, sep="\n  ")
    return 0 if not falhas else 1
if __name__ == "__main__":
    sys.exit(main())

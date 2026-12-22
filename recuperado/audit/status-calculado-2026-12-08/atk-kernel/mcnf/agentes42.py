#!/usr/bin/env python3
"""Segunda geração (A22–A42): 21 agentes sobre a base de agentes21.py. Total 42.

Mesmas regras: nenhum prova ou declara matemática; só o kernel. Execução determinística só onde
é real (A30/A31 tabela de valores-lixo, A36 busca finita de contraexemplos, A37 hipóteses dos
teoremas condicionais, A39 símbolos comuns, A19/A21 via agentes21). O resto fica `proposta`.
Uso (de atk-kernel/):  python3 -I mcnf/agentes42.py     Escreve só mcnf/equipe42/.
"""
import glob, importlib.util, json, math, os, re, sys
AQUI = os.path.dirname(os.path.abspath(__file__)); RAIZ = os.path.dirname(AQUI); OUT = os.path.join(AQUI, "equipe42")
os.makedirs(OUT, exist_ok=True)

def prop(m): return lambda: {"missao": m, "execucao": "proposta: sem execução determinística; exige matemática nova ou Lean"}

def a30_a31():
    ieee = {"0/0": "nan", "1/0": "inf", "log(0)": "-inf", "sqrt(-1)": "nan", "0**0": 1.0, "0**pi": 0.0}
    mathlib = {"0/0": 0, "1/0": 0, "log(0)": 0, "sqrt(-1)": 0, "0**0": 1, "0**pi": 0}
    return {"mathlib_valor_lixo": mathlib, "ieee754": ieee,
            "divergem": [k for k in mathlib if str(mathlib[k]) != str(ieee[k]) and not (isinstance(ieee[k], float) and ieee[k] == mathlib[k])],
            "regra": "enunciado que dependa de um destes valores precisa de condição lateral explícita (REGRAS_QDC Q5)"}

def a36():
    B, E = 100, range(3, 8); pot = {}
    for c in range(1, B + 1):
        for z in E: pot.setdefault(c ** z, []).append((c, z))
    ach = []
    for a in range(1, B + 1):
        for b in range(a, B + 1):
            if math.gcd(a, b) != 1: continue
            for x in E:
                for y in E:
                    for (c, z) in pot.get(a ** x + b ** y, []):
                        if math.gcd(a, c) == 1 and math.gcd(b, c) == 1: ach.append((a, x, b, y, c, z))
    return {"busca": f"a,b,c<={B}, expoentes 3..7, gcd=1 aos pares", "contraexemplos_encontrados": ach,
            "escopo": "busca finita: não prova Beal (famílias infinitas não são cobertas)"}

def a37():
    r = {}
    for f in sorted(glob.glob(os.path.join(RAIZ, "ATK/Conditional/*.lean"))):
        t = open(f, encoding="utf-8").read()
        for m in re.finditer(r"theorem\s+(\w+_conditional)\b(.*?):=", t, re.S):
            hip = re.findall(r"\((h\w*)\s*:\s*([^)]*)\)", m.group(2))
            r[os.path.basename(f)[:-5] + "." + m.group(1)] = [{"nome": n, "tipo": ty.strip()} for n, ty in hip]
    return {"hipoteses_dos_condicionais": r, "nota": "cada hipótese listada é um obstáculo aberto que o teorema condicional assume"}

def a39(r37):
    toks = {}
    for k, hs in r37["hipoteses_dos_condicionais"].items():
        s = set()
        for h in hs: s |= set(re.findall(r"[A-Za-z_][\w.]*", h["tipo"]))
        toks[k] = s
    ks = list(toks); comuns = {}
    for i in range(len(ks)):
        for j in range(i + 1, len(ks)):
            c = sorted(toks[ks[i]] & toks[ks[j]] - {"Prop", "Type"})
            if c: comuns[f"{ks[i]}~{ks[j]}"] = c
    return {"simbolos_comuns_entre_hipoteses": comuns, "nota": "nomes iguais não são invariante matemático; são pistas"}

def a19_a21():
    r = json.load(open(os.path.join(AQUI, "equipe21", "resultado.json"), encoding="utf-8"))["agentes"]
    return {"A19": r["A19"]["resultado"], "A21": r["A21"]["resultado"]}

def main():
    os.system(f'{sys.executable} -I {os.path.join(AQUI, "agentes21.py")} >/dev/null 2>&1')
    r37 = a37()
    spec = importlib.util.spec_from_file_location("frontier_agents", os.path.join(AQUI, "frontier_agents.py"))
    frontier = importlib.util.module_from_spec(spec); spec.loader.exec_module(frontier)
    exact = frontier.execute(r37, RAIZ)
    L = [("A22", "SPECTRAL", "Teoria espectral, operadores e autovalores", prop("Teoria espectral, operadores e autovalores")),
     ("A23", "GEOMETRY", "Geometria algébrica, diferencial e não comutativa", prop("Geometria algébrica, diferencial e não comutativa")),
     ("A24", "TOPOLOGY", "Topologia, cohomologia e invariantes", prop("Topologia, cohomologia e invariantes")),
     ("A25", "ARITHMETIC", "Teoria dos números, funções L e formas modulares", prop("Teoria dos números, funções L e formas modulares")),
     ("A26", "DYNAMICS", "Sistemas dinâmicos, recorrências e singularidades", prop("Sistemas dinâmicos, recorrências e singularidades")),
     ("A27", "VARIATIONAL", "Princípios variacionais, minimização e coerção", prop("Princípios variacionais, minimização e coerção")),
     ("A28", "UNIVERSALITY", "Passagem do local ao global e uniformidade", prop("Passagem do local ao global e uniformidade")),
     ("A29", "NONE", "Ausência parametrizada de objetos", prop("Ausência parametrizada de objetos")),
     ("A30", "NAN", "Resultados inválidos e recuperação de domínio", a30_a31),
     ("A31", "UNDEFINED", "Singularidades e extensões de operadores", a30_a31),
     ("A32", "INFINITY", "Hierarquias infinitas e compactificação", prop("Hierarquias infinitas e compactificação")),
     ("A33", "ZERO", "Zeros direcionados e infinitesimais", prop("Zeros direcionados e infinitesimais")),
     ("A34", "EXACTPOINT", "Pontos exatos, relações e correlações", prop("Pontos exatos, relações e correlações")),
     ("A35", "TRANSFINITE", "Ordinais, cardinais e hierarquias transfinitas", prop("Ordinais, cardinais e hierarquias transfinitas")),
     ("A36", "COUNTEREXAMPLE", "Encontrar contraexemplos e eliminar rotas falsas", a36),
     ("A37", "INVERSE", "Reconstruir hipóteses a partir dos enunciados", lambda: exact["A37"]),
     ("A38", "SYNTHESIS", "Sintetizar demonstrações a partir de lemas existentes", lambda: exact["A38"]),
     ("A39", "INVARIANT", "Descobrir invariantes compartilhados", lambda: exact["A39"]),
     ("A40", "CYCLE", "Identificar ciclos contrativos matematicamente válidos", lambda: exact["A40"]),
     ("A41", "TRANSFER", "Transportar teoremas entre domínios compatíveis", lambda: exact["A41"]),
     ("A42", "WITNESS", "Construir testemunhas concretas para os produtores", lambda: exact["A42"])]
    res = {a: {"nome": n, "missao": m, "resultado": f()} for a, n, m, f in L}
    exe = [a for a in res if "proposta" not in str(res[a]["resultado"].get("execucao", ""))]
    json.dump({"agentes": res, "com_execucao": exe, "apenas_propostos": [a for a in res if a not in exe], "certificadores_reaproveitados": a19_a21(),
               "aviso": "agentes não resolvem conjecturas; autoridade = kernel"}, open(os.path.join(OUT, "resultado.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print("A22–A42: com execução", exe, "| propostos", 21 - len(exe))
    print("A36:", res["A36"]["resultado"]); print("A30:", res["A30"]["resultado"]["divergem"])
    for k, v in r37["hipoteses_dos_condicionais"].items(): print("A37", k, [h["nome"] + ":" + h["tipo"][:40] for h in v])
    print("A39:", list(res["A39"]["resultado"]["simbolos_comuns_entre_hipoteses"].items())[:3])
if __name__ == "__main__":
    sys.exit(main())

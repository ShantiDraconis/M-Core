#!/usr/bin/env python3
"""Gerador-juiz dos lemas dos produtores: estado, juízo e fechamento automático.

O registro (`scripts/lemas.json`) só aponta arquivos, moldes, provas e testes. Tudo o que é
decidido sai do kernel aqui; nada é digitado.

ESTADO (por lema)
  LogicalTruth  arquivo compila, `#print axioms` da prova ⊆ {propext, Classical.choice,
                Quot.sound}, fonte sem sorry/admit/axiom.
  NumericTruth  sem prova no kernel, com cálculo registrado; valor lido do arquivo de dados e
                comparado em aritmética racional exata. Nunca vira LogicalTruth.
  Unresolved    nenhum dos dois; causa matemática registrada ou motivo técnico.

REGRAS DO JUÍZO
  R1  Molde fechado: `def … : Prop` sem variáveis livres, `autoImplicit false`, sem
      sorry/admit/axiom. A prova entra depois como `theorem x : Molde`.
  R2  Quantificadores: cada teste é um teorema (refutação de uma ordem trocada, ou
      trivialidade de uma variante). Ordem sem teste certificado = pendente.
  R3  Domínio: testemunha de não vacuidade e ausência de valor-lixo (integral de Bochner com
      `Integrable`, `sSup`/`⨅` com limitação ou singleton, divisão com denominador ≠ 0),
      cada uma por teorema certificado. Pendências ficam listadas.
  R4  Fidelidade: o alvo de cada linha liga-se ao texto oficial por teorema (ex. `clayA_iff`).
  R5  Circularidade: o grafo de dependências não tem ciclos.
  R6  Um núcleo com `molde ↔ alvo` certificado é o próprio problema: alerta.
  R7  Um condicional `H → alvo` é REFORMULAÇÃO se `H ↔ alvo` ou `alvo → H` está certificado;
      REFORÇO se H é registrado como mais forte; senão REDUÇÃO com recíproca não provada.
  R8  Fechamento só por teorema sem hipóteses (o portão `universal_green.py` decide a linha;
      este script não o altera).
  R9  Fechamento automático (`--fechar`): para moldes sem prova, tenta uma bateria de táticas
      com limite de heartbeats; sucesso é recompilado e auditado como qualquer prova.
  R10 Núcleo fechado por tática genérica = alerta: o molde provavelmente não é o enunciado
      pretendido (quantificador ou domínio frouxo).

Uso: python3 scripts/lemas.py [--sem-lean] [--fechar]
Saída: reports/lemas.json e reports/lemas.md (reports/ está no .gitignore).
"""
import csv, json, os, re, shutil, subprocess, sys
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REG = json.load(open(os.path.join(ROOT, "scripts", "lemas.json"), encoding="utf-8"))
SEM_LEAN = "--sem-lean" in sys.argv or shutil.which("lake") is None
FECHAR = "--fechar" in sys.argv and not SEM_LEAN
BATERIA = ["aesop", "simp_all", "positivity", "nlinarith", "norm_num", "decide", "exact?"]
AUTO_DIR = os.path.join(ROOT, ".lake", "lemas_auto")


def modulo(path):
    return path[:-len(".lean")].replace("/", ".")


def sem_comentarios(src):
    return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", src, flags=re.S))


def flags(path):
    s = sem_comentarios(open(os.path.join(ROOT, path), encoding="utf-8").read())
    return [w for w in ("sorry", "admit") if re.search(rf"\b{w}\b", s)] + \
           (["axiom"] if re.search(r"^\s*axiom\s", s, re.M) else [])


def run(cmd, timeout=3600):
    p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout + p.stderr


_cache = {}
def compilar(path, imports=()):
    """Constrói os imports (lake build) e elabora o arquivo (lake env lean)."""
    chave = (path, tuple(imports))
    if chave in _cache:
        return _cache[chave]
    try:
        for m in imports:
            rc, out = run(["lake", "build", m])
            if rc != 0:
                _cache[chave] = ("ERRO", {}, out[-2000:])
                return _cache[chave]
        rc, out = run(["lake", "env", "lean", path])
        ax = {m.group(1): [a.strip() for a in m.group(2).split(",") if a.strip()]
              for m in re.finditer(r"'(\S+?)' depends on axioms: \[([^\]]*)\]", out, re.S)}
        ax.update({m.group(1): [] for m in re.finditer(r"'(\S+?)' does not depend on any axioms", out)})
        _cache[chave] = ("OK" if rc == 0 else "ERRO", ax, out[-2000:])
    except Exception as e:  # noqa: BLE001
        _cache[chave] = ("ERRO", {}, str(e))
    return _cache[chave]


def sonda(teorema, arquivo):
    """Arquivo mínimo que importa o módulo e roda #print axioms no teorema."""
    os.makedirs(AUTO_DIR, exist_ok=True)
    nome = re.sub(r"\W", "_", teorema) + ".lean"
    path = os.path.relpath(os.path.join(AUTO_DIR, "sonda_" + nome), ROOT)
    open(os.path.join(ROOT, path), "w", encoding="utf-8").write(
        f"import {modulo(arquivo)}\n\n#print axioms {teorema}\n")
    return path


def certificado(teorema, arquivo, imports=()):
    """(True, axiomas) se o teorema está no kernel com os axiomas padrão; senão (False, motivo).
    Para um módulo do ATK, usa uma sonda (import + #print axioms), que vale também para teoremas
    de arquivos que não imprimem seus próprios axiomas."""
    if SEM_LEAN:
        return False, "não compilado (sem toolchain Lean)"
    if arquivo.startswith("ATK/"):
        st, ax, _ = compilar(sonda(teorema, arquivo), [modulo(arquivo)])
    else:
        st, ax, _ = compilar(arquivo, imports)
    a = ax.get(teorema)
    if st != "OK":
        return False, "arquivo não compila"
    if a is None:
        return False, "sem saída de #print axioms para " + teorema
    if not set(a) <= ALLOWED:
        return False, "axiomas extras: " + ", ".join(sorted(set(a) - ALLOWED))
    fl = flags(arquivo) if arquivo.startswith("ATK/Lemas/") else []
    if fl:
        return False, "fonte contém " + ", ".join(fl)
    return True, a


def numerico(n):
    with open(os.path.join(ROOT, n["fonte"]), encoding="utf-8") as f:
        row = next(r for r in csv.DictReader(f) if int(r["N"]) == int(n["N"]))
    v, lim = Fraction(row[n["coluna"]]), Fraction(n["limite"])
    return {"tipo": "NumericTruth", "proposicao": n["proposicao"], "alvo": lim - v > 0,
            "coeficiente": str(lim - v),
            "parametros": {"fonte": n["fonte"], "N": n["N"], n["coluna"]: row[n["coluna"]],
                           "limite": n["limite"]},
            "alcance": f"um único N = {n['N']}; não estabelece o quantificador do molde"}


def auto_fechar(l):
    """R9: tenta fechar um molde-constante com cada tática da bateria, em arquivo próprio."""
    if not re.fullmatch(r"[\w.']+", l["molde"]):
        return None
    os.makedirs(AUTO_DIR, exist_ok=True)
    base = modulo(l["arquivo"])
    nome = "ATK.Lemas.Auto." + re.sub(r"\W", "_", l["id"])
    for tac in BATERIA:
        path = os.path.relpath(os.path.join(AUTO_DIR, f"{l['id']}_{BATERIA.index(tac)}.lean"), ROOT)
        open(os.path.join(ROOT, path), "w", encoding="utf-8").write(
            f"import {base}\n\nset_option maxHeartbeats 200000 in\n"
            f"theorem {nome} : {l['molde']} := by\n  unfold {l['molde']}\n  {tac}\n\n"
            f"#print axioms {nome}\n")
        ok, info = certificado(nome, path, imports=[base])
        if ok:
            return {"tatica": tac, "arquivo": path, "teorema": nome, "axiomas": info}
    return None


def estado(l):
    base = {"id": l["id"], "linha": l["linha"], "arquivo": l["arquivo"], "molde": l["molde"]}
    motivo = None
    if l.get("prova"):
        ok, info = certificado(l["prova"], l["arquivo"])
        if ok:
            return dict(base, tipo="LogicalTruth", valor=True,
                        evidencia=[l["prova"], l["arquivo"]] + info,
                        alcance=l.get("externo", "ATK + Mathlib"))
        motivo = info
    elif FECHAR:
        a = auto_fechar(l)
        if a:
            return dict(base, tipo="LogicalTruth", valor=True,
                        evidencia=[a["teorema"], a["arquivo"]] + a["axiomas"],
                        alcance="fechado por tática genérica: " + a["tatica"], auto=a)
    if l.get("numerico"):
        return dict(base, **numerico(l["numerico"]), causa_logica=l.get("causa") or motivo)
    return dict(base, tipo="Unresolved", causa=motivo or l.get("causa") or "sem prova registrada")


def teste(t):
    if "pendente" in t:
        return "pendente: " + t["pendente"]
    ok, info = certificado(t["teorema"], t["arquivo"])
    return ("ok: " if ok else f"não certificado ({info}): ") + t["julga"]


def ciclos(por_id):
    cor, achados = {}, []
    def dfs(u, pilha):
        cor[u] = 1
        for v in por_id[u].get("dependencias", []):
            if cor.get(v) == 1:
                achados.append(pilha[pilha.index(v):] + [v])
            elif not cor.get(v) and v in por_id:
                dfs(v, pilha + [v])
        cor[u] = 2
    for u in por_id:
        if not cor.get(u):
            dfs(u, [u])
    return achados


def juizo(l, por_id, est):
    j = {"quantificadores": [teste(t) for t in l.get("quantificadores", [])],
         "dominio": [teste(t) for t in l.get("dominio", [])], "alertas": []}
    eq = l.get("equivalencia_alvo")
    if eq:
        ok, _ = certificado(eq["teorema"], eq["arquivo"])
        j["circularidade"] = ("núcleo ≡ alvo (certificado): " if ok else
                              "núcleo ≡ alvo (registrado, não certificado): ") + eq["julga"]
        if ok:
            j["alertas"].append("R6: o núcleo é o próprio problema; a decomposição não reduziu a dificuldade")
    elif l.get("hipoteses"):
        cls, why = None, []
        for h in l["hipoteses"]:
            e = por_id[h].get("equivalencia_alvo")
            if e and certificado(e["teorema"], e["arquivo"])[0]:
                cls = "REFORMULAÇÃO"; why.append(f"{h} ≡ alvo")
            elif por_id[h].get("mais_forte_que_alvo"):
                cls = cls or "REFORÇO"; why.append(f"{h} mais forte que o alvo")
        r = l.get("reciproca")
        if not cls and r and "teorema" in r and certificado(r["teorema"], r["arquivo"])[0]:
            cls = "REFORMULAÇÃO"; why.append("recíproca certificada: " + r["julga"])
        if not cls:
            pend = (r or {}).get("pendente") or (r or {}).get("julga") or "recíproca não registrada"
            cls = "REDUÇÃO (recíproca não provada)"; why.append(pend)
            if SEM_LEAN:
                cls = "indeterminado até compilar"
        j["circularidade"] = f"{cls}: " + "; ".join(why)
    else:
        j["circularidade"] = "incondicional"
    if l.get("externo"):
        j["alertas"].append("dependência externa: " + l["externo"])
    if l.get("condicao_extra"):
        j["alertas"].append("alcance restrito: " + l["condicao_extra"])
    if l.get("nucleo") and est.get("auto"):
        j["alertas"].append("R10: núcleo fechado por tática genérica — rever quantificadores e domínio")
    return j


def main():
    lemas = REG["lemas"]
    por_id = {l["id"]: l for l in lemas}
    est = {l["id"]: estado(l) for l in lemas}
    res = [dict(est[l["id"]], juizo=juizo(l, por_id, est[l["id"]])) for l in lemas]
    fid = {k: (teste(dict(v["fidelidade"], julga="fidelidade ao texto oficial"))
               if "fidelidade" in v else "enunciado da Mathlib")
           for k, v in REG.get("alvos", {}).items()}
    out = {"modo": "sem Lean" if SEM_LEAN else ("lake + fechamento" if FECHAR else "lake"),
           "ciclos": ciclos(por_id), "fidelidade": fid, "lemas": res}
    os.makedirs(os.path.join(ROOT, "reports"), exist_ok=True)
    json.dump(out, open(os.path.join(ROOT, "reports", "lemas.json"), "w", encoding="utf-8"),
              indent=1, ensure_ascii=False)
    det = {"LogicalTruth": lambda r: r["evidencia"][0],
           "NumericTruth": lambda r: f"{r['proposicao']} (margem {float(Fraction(r['coeficiente'])):.6g})",
           "Unresolved": lambda r: r["causa"]}
    md = ["# Lemas dos produtores — estado e juízo calculados", "", f"Modo: {out['modo']}.",
          f"Ciclos no grafo: {out['ciclos'] or 'nenhum'}.",
          "Fidelidade dos alvos: " + "; ".join(f"{k}: {v}" for k, v in fid.items()), "",
          "| Lema | Estado | Detalhe | Circularidade | Alertas |", "|---|---|---|---|---|"]
    for r in res:
        j = r["juizo"]
        md.append(f"| {r['id']} | {r['tipo']} | {det[r['tipo']](r)} | {j['circularidade']} | "
                  f"{'; '.join(j['alertas']) or '—'} |")
    md += ["", "## Quantificadores e domínio", ""]
    for r in res:
        for k in ("quantificadores", "dominio"):
            for t in r["juizo"][k]:
                md.append(f"- {r['id']} · {k}: {t}")
    open(os.path.join(ROOT, "reports", "lemas.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")
    print("\n".join(md))


if __name__ == "__main__":
    main()

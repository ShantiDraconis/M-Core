#!/usr/bin/env python3
"""Estado calculado dos lemas dos produtores (LogicalTruth / NumericTruth / Unresolved).

Nada é digitado: `scripts/lemas.json` só diz onde está cada lema, qual teorema o fecharia e qual
evidência numérica existe. O estado sai daqui:

* LogicalTruth  — o arquivo compila, `#print axioms` do teorema de prova dá só
                  {propext, Classical.choice, Quot.sound} e o arquivo não tem sorry/admit/axiom;
* NumericTruth  — não há prova no kernel, mas há um cálculo registrado; o valor é lido do arquivo
                  de dados e comparado em aritmética racional exata (observação, não prova);
* Unresolved    — nenhum dos dois, com a causa (matemática registrada, ou o motivo técnico:
                  não compilado, erro, axioma extra).

Não altera nenhum portão, flag ou relatório do auditor: grava só reports/lemas.{json,md}.
O portão continua sendo `universal_green.py`.

Uso: python3 scripts/lemas.py            (compila com `lake env lean`)
     python3 scripts/lemas.py --sem-lean (só lê os arquivos; tudo sem prova vira Unresolved)
"""
import csv, json, os, re, shutil, subprocess, sys
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REG = json.load(open(os.path.join(ROOT, "scripts", "lemas.json"), encoding="utf-8"))
SEM_LEAN = "--sem-lean" in sys.argv or shutil.which("lake") is None


def sem_comentarios(src):
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def flags(path):
    s = sem_comentarios(open(os.path.join(ROOT, path), encoding="utf-8").read())
    return [w for w in ("sorry", "admit") if re.search(rf"\b{w}\b", s)] + \
           (["axiom"] if re.search(r"^\s*axiom\s", s, re.M) else [])


_cache = {}
def compilar(path):
    if path in _cache:
        return _cache[path]
    try:
        p = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, capture_output=True,
                           text=True, timeout=3600)
        out = p.stdout + p.stderr
        ax = {m.group(1): [a.strip() for a in m.group(2).split(",") if a.strip()]
              for m in re.finditer(r"'(\S+?)' depends on axioms: \[([^\]]*)\]", out, re.S)}
        ax.update({m.group(1): [] for m in re.finditer(r"'(\S+?)' does not depend on any axioms", out)})
        r = ("OK" if p.returncode == 0 else "ERRO", ax, out[-2000:])
    except Exception as e:  # noqa: BLE001
        r = ("ERRO", {}, str(e))
    _cache[path] = r
    return r


def numerico(n):
    with open(os.path.join(ROOT, n["fonte"]), encoding="utf-8") as f:
        row = next(r for r in csv.DictReader(f) if int(r["N"]) == int(n["N"]))
    v, lim = Fraction(row[n["coluna"]]), Fraction(n["limite"])
    margem = lim - v
    return {"tipo": "NumericTruth", "proposicao": n["proposicao"], "origem": True,
            "alvo": margem > 0, "coeficiente": str(margem), "ordem": 1,
            "parametros": {"fonte": n["fonte"], "N": n["N"], n["coluna"]: row[n["coluna"]],
                           "limite": n["limite"]},
            "alcance": f"um único N = {n['N']}; não estabelece o quantificador do molde"}


def estado(l):
    base = {"id": l["id"], "linha": l["linha"], "arquivo": l["arquivo"], "molde": l["molde"]}
    if l.get("prova"):
        if SEM_LEAN:
            motivo = "não compilado (sem toolchain Lean)"
        else:
            st, ax, log = compilar(l["arquivo"])
            fl = flags(l["arquivo"])
            a = ax.get(l["prova"])
            if st != "OK":
                motivo = "arquivo não compila"
            elif a is None:
                motivo = "sem saída de #print axioms para " + l["prova"]
            elif not set(a) <= ALLOWED:
                motivo = "axiomas extras: " + ", ".join(sorted(set(a) - ALLOWED))
            elif fl:
                motivo = "fonte contém " + ", ".join(fl)
            else:
                return dict(base, tipo="LogicalTruth", valor=True,
                            evidencia=[l["prova"], l["arquivo"]] + a,
                            alcance=l.get("externo", "ATK + Mathlib"))
        if not l.get("numerico"):
            return dict(base, tipo="Unresolved", causa=motivo, parametros={"prova": l["prova"]})
    if l.get("numerico"):
        return dict(base, **numerico(l["numerico"]),
                    causa_logica=l.get("causa"))
    return dict(base, tipo="Unresolved", causa=l.get("causa") or "sem prova registrada",
                parametros={})


def main():
    res = [estado(l) for l in REG["lemas"]]
    os.makedirs(os.path.join(ROOT, "reports"), exist_ok=True)
    json.dump({"modo": "sem Lean" if SEM_LEAN else "lake env lean", "lemas": res},
              open(os.path.join(ROOT, "reports", "lemas.json"), "w", encoding="utf-8"),
              indent=1, ensure_ascii=False)
    md = ["# Lemas dos produtores — estado calculado", "",
          f"Modo: {'sem Lean (nenhuma prova verificada)' if SEM_LEAN else 'lake env lean'}.", "",
          "| Lema | Linha | Estado | Detalhe |", "|---|---|---|---|"]
    for r in res:
        det = {"LogicalTruth": lambda r: ", ".join(r["evidencia"][:1]),
               "NumericTruth": lambda r: f"{r['proposicao']} (margem {float(Fraction(r['coeficiente'])):.6g})",
               "Unresolved": lambda r: r["causa"]}[r["tipo"]](r)
        md.append(f"| {r['id']} | {r['linha']} | {r['tipo']} | {det} |")
    open(os.path.join(ROOT, "reports", "lemas.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")
    print("\n".join(md))


if __name__ == "__main__":
    main()

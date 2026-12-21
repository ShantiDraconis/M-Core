#!/usr/bin/env python3
"""Registro incremental de commits, sem promover evidências a provas."""
import argparse
import datetime
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

SCHEMA = "mcore.commit-provenance.v1"
ID = re.compile(r"(?<![A-Za-z0-9])(?:O1m|O[1-8]|B(?:10|[1-9])|L[1-5])(?![A-Za-z0-9])", re.I)


def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], check=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE).stdout


def read_json(path, default):
    return json.loads(path.read_text(encoding="utf-8")) if path.exists() else default


def save(path, obj):
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("w", encoding="utf-8") as handle:
        json.dump(obj, handle, ensure_ascii=True, separators=(",", ":"), sort_keys=True)
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(tmp, path)


def utc(s):
    return datetime.datetime.fromisoformat(s).astimezone(datetime.timezone.utc).isoformat()


def scan(repo, out):
    key = repo.name
    path = out / (key + ".json")
    data = read_json(path, {"schema": SCHEMA, "repositorio": key, "commits": {}})
    if data.get("schema") != SCHEMA or data.get("repositorio") != key:
        raise ValueError("registro incompatível; preservado")
    commits = data["commits"]
    rows = git(repo, "log", "--all", "--format=%H%x09%P%x09%cI%x09%aI", "--no-patch").decode().splitlines()
    shallow_path = Path(git(repo, "rev-parse", "--path-format=absolute", "--git-path", "shallow").decode().strip())
    boundaries = set(shallow_path.read_text().splitlines()) if shallow_path.exists() else set()
    seen = set()
    count = 0
    updated = 0
    for row in rows:
        sha, parents, committed, authored = row.split("\t")
        seen.add(sha)
        previous = commits.get(sha)
        if previous and (previous.get("caminhos_estado") == "registrados" or sha in boundaries):
            continue
        if sha in boundaries:
            # A fronteira rasa não revela a diferença para o pai; nunca fingir que é commit raiz.
            header = git(repo, "cat-file", "-p", sha).split(b"\n\n", 1)[0]
            parents = " ".join(line[7:].decode() for line in header.splitlines() if line.startswith(b"parent "))
            paths = []
        else:
            files = git(repo, "diff-tree", "-r", "--root", "-m", "--no-commit-id", "--name-only", "-z", sha)
            paths = sorted(set(x.decode("utf-8", "surrogateescape") for x in files.split(b"\0") if x))
        candidates = sorted(set(m.group().upper().replace("O1M", "O1m") for p in paths for m in ID.finditer(p)))
        commits[sha] = {"pais": parents.split(), "commit_utc": utc(committed), "autor_utc": utc(authored),
                        "json_alterados": [p for p in paths if p.lower().endswith(".json")],
                        "lean_alterados": [p for p in paths if p.lower().endswith(".lean")],
                        "n_arquivos": len(paths) if sha not in boundaries else "NAO_DETERMINADO",
                        "caminhos_estado": "fronteira_rasa" if sha in boundaries else "registrados",
                        "obrigacoes_candidatas_por_caminho": candidates}
        if previous is None:
            count += 1
        updated += 1
        if updated % 200 == 0:
            save(path, data)
    refs = git(repo, "for-each-ref", "--format=%(refname)%09%(objectname)").decode().splitlines()
    data["refs_atuais"] = dict(r.split("\t", 1) for r in refs)
    data["clone_raso"] = git(repo, "rev-parse", "--is-shallow-repository").decode().strip() == "true"
    data["alcancaveis_na_varredura"] = len(seen)
    data["total_preservado"] = len(commits)
    data["novos"] = count
    data["fronteiras_rasas"] = sum(v.get("caminhos_estado") == "fronteira_rasa" for v in commits.values())
    data["escopo"] = "commits alcançáveis nas refs clonadas; preserva registros de rodadas anteriores"
    data["classificacao_obrigacoes"] = "heurística por caminho; não é prova nem associação verificada"
    # Índice inverso: caminho JSON -> SHA, e obrigação candidata -> SHA; cada commit fica no registro canônico.
    by_json, by_id = {}, {}
    for sha, entry in commits.items():
        for p in entry["json_alterados"]:
            by_json.setdefault(p, []).append(sha)
        for oid in entry["obrigacoes_candidatas_por_caminho"]:
            by_id.setdefault(oid, []).append(sha)
    data["por_json"] = {k: sorted(v) for k, v in by_json.items()}
    data["por_obrigacao_candidata"] = {k: sorted(v) for k, v in by_id.items()}
    save(path, data)
    return {"arquivo": path.name, "novos": count, "total": len(commits), "alcancaveis": len(seen),
            "clone_raso": data["clone_raso"], "fronteiras_rasas": data["fronteiras_rasas"]}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--saida", required=True)
    ap.add_argument("repos", nargs="+")
    a = ap.parse_args()
    out = Path(a.saida)
    out.mkdir(parents=True, exist_ok=True)
    index_path = out / "COMMIT_INDEX.json"
    index = read_json(index_path, {"schema": SCHEMA, "repositorios": {}})
    erros = {}
    novos = 0
    for name in a.repos:
        repo = Path(name)
        try:
            if shutil.disk_usage(out).free < 64 * 1024 * 1024:
                raise RuntimeError("volume com menos de 64 MiB livres; checkpoint preservado")
            index["repositorios"][repo.name] = scan(repo, out)
            novos += index["repositorios"][repo.name]["novos"]
        except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
            erros[repo.name] = type(exc).__name__
        index["erros_ultima_varredura"] = erros
        index["atualizado_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        index["certificate_issued"] = False
        save(index_path, index)
    print("SHANTI_COMMITS_SUMMARY " + json.dumps({"repositorios": len(index["repositorios"]),
          "total_registros": sum(v["total"] for v in index["repositorios"].values()),
          "novos": novos,
          "erros": erros, "certificate_issued": False}))
    return int(bool(erros))


if __name__ == "__main__":
    raise SystemExit(main())

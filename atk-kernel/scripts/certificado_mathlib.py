#!/usr/bin/env python3
"""Certificado das declarações novas contra a Mathlib fixada no lake-manifest do atk-kernel.

Roda `lake env lean` num arquivo temporário que importa ATK e ATKExtra e, para cada nome, verifica
existência e `Lean.collectAxioms` (transitivo). Grava registro/CERTIFICADO_MATHLIB_<data>.json com
Lean, commit da Mathlib, sha256 do lake-manifest e do lean-toolchain, commit das fontes e o
resultado de cada declaração.

Uso (em atk-kernel/):  python3 scripts/certificado_mathlib.py NOME1 NOME2 ...
       ou             python3 scripts/certificado_mathlib.py --de-arquivo nomes.txt
"""
import datetime
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

KERNEL = Path(__file__).resolve().parent.parent
REPO = KERNEL.parent

LEAN = r'''import ATK
import ATKExtra
open Lean Elab Command

def padrao : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#certificar" : command => do
  let some src := (← IO.getEnv "CERT_IN") | throwError "falta CERT_IN"
  let some dst := (← IO.getEnv "CERT_OUT") | throwError "falta CERT_OUT"
  let env ← getEnv
  let mut out : Array Json := #[]
  for s in ((← IO.FS.readFile src).splitOn "\n").filter (· ≠ "") do
    let n := s.toName
    if env.contains n then
      let axs ← liftCoreM (collectAxioms n)
      let mod := match env.getModuleIdxFor? n with
        | some i => (env.header.moduleNames[i.toNat]!).toString
        | none => "?"
      out := out.push (Json.mkObj [("declaracao", toJson s), ("existe", toJson true), ("modulo", toJson mod),
        ("axiomas", toJson (axs.map toString).toList),
        ("so_axiomas_padrao", toJson (axs.all (padrao.contains ·)))])
    else
      out := out.push (Json.mkObj [("declaracao", toJson s), ("existe", toJson false)])
  IO.FS.writeFile dst ((Json.arr out).pretty ++ "\n")

#certificar
'''


def sha256(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main():
    args = sys.argv[1:]
    if args[:1] == ["--de-arquivo"]:
        nomes = [l.strip() for l in Path(args[1]).read_text().splitlines() if l.strip()]
    else:
        nomes = args
    man = json.loads((KERNEL / "lake-manifest.json").read_text())
    mathlib = next(p["rev"] for p in man["packages"] if p["name"] == "mathlib")
    with tempfile.TemporaryDirectory() as td:
        src, dst, lf = Path(td) / "n.txt", Path(td) / "o.json", Path(td) / "Cert.lean"
        src.write_text("\n".join(nomes) + "\n")
        lf.write_text(LEAN)
        r = subprocess.run(["lake", "env", "lean", str(lf)], cwd=KERNEL, capture_output=True, text=True,
                           env=dict(os.environ, CERT_IN=str(src), CERT_OUT=str(dst)))
        if r.returncode != 0:
            sys.stderr.write(r.stdout[-3000:] + r.stderr[-3000:])
            raise SystemExit("falhou")
        res = json.loads(dst.read_text())
    commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=REPO, capture_output=True, text=True).stdout.strip()
    out = {
        "schema": "mcore.certificado-mathlib.v1",
        "gerado_em": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%MZ"),
        "lean": (KERNEL / "lean-toolchain").read_text().strip(),
        "mathlib_commit": mathlib,
        "sha256_lake_manifest": sha256(KERNEL / "lake-manifest.json"),
        "sha256_lean_toolchain": sha256(KERNEL / "lean-toolchain"),
        "commit_base_das_fontes": commit,
        "build": "lake build ATK ATKExtra FINAL_ROOT do código-fonte (Mathlib compilada da fonte; cache oficial bloqueado no ambiente)",
        "criterio": "existe no ambiente de ATK + ATKExtra e Lean.collectAxioms ⊆ {propext, Classical.choice, Quot.sound}",
        "declaracoes": res,
        "todas_ok": all(x.get("existe") and x.get("so_axiomas_padrao") for x in res),
    }
    dst = REPO / "registro" / f"CERTIFICADO_MATHLIB_{datetime.date.today().strftime('%Y%m%d')}.json"
    dst.write_text(json.dumps(out, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(dst, "todas_ok =", out["todas_ok"], len(res))


if __name__ == "__main__":
    main()

"""Checkpoint do gate: resultado com o mesmo sha256 e o mesmo fecho_sha256 não recompila; mudança no fecho recompila."""
import hashlib
import json
import os
import subprocess
import sys

RUNNER = os.path.join(os.path.dirname(__file__), "..", "..", "atk-kernel", "gate", "delta_lotes.py")


def _arvore(tmp):
    ak = tmp / "ak"
    (ak / "ATK").mkdir(parents=True)
    (ak / "gate").mkdir()
    (ak / "ATK" / "A.lean").write_text("theorem a : True := trivial\n")
    (ak / "ATK" / "B.lean").write_text("import ATK.A\ntheorem b : True := trivial\n")
    (ak / "pinado.txt").write_text("pin\n")
    h = hashlib.sha256(b"pin\n").hexdigest()
    (ak / "gate" / "PIN.sha256").write_text(f"{h}  pinado.txt\n")
    plano = {"lotes": [{"lote": 1, "n_modulos": 2, "modulos": [
        {"modulo": "ATK.A", "arquivo": "atk-kernel/ATK/A.lean", "depende_no_delta": []},
        {"modulo": "ATK.B", "arquivo": "atk-kernel/ATK/B.lean", "depende_no_delta": ["ATK.A"]}]}]}
    (ak / "gate" / "delta_lotes.json").write_text(json.dumps(plano))
    lake = tmp / "lake"
    lake.write_text("#!/bin/bash\n[ \"$1\" = env ] && echo \"'X.y' depends on axioms: [propext]\"\nexit 0\n")
    lake.chmod(0o755)
    return ak, lake


def _rodar(ak, lake, ck, out, commit):
    out.mkdir(exist_ok=True)
    env = dict(os.environ, GATE_LAKE=str(lake), GATE_CHECKPOINT_DIR=str(ck), TARGET_SHA=commit)
    env.pop("RAILWAY_GIT_COMMIT_SHA", None)
    r = subprocess.run([sys.executable, "-I", os.path.abspath(RUNNER), str(out)], cwd=ak, env=env,
                       capture_output=True, text=True, check=True)
    linhas = [json.loads(l[len("DELTA_RESULT "):]) for l in r.stdout.splitlines() if l.startswith("DELTA_RESULT ")]
    return {d["modulo"]: d["estado"] for d in linhas}


def test_checkpoint_retoma_so_o_que_falta(tmp_path):
    ak, lake = _arvore(tmp_path)
    ck = tmp_path / "ck"
    assert _rodar(ak, lake, ck, tmp_path / "o1", "c1") == {"ATK.A": "COMPILADO", "ATK.B": "COMPILADO"}
    assert _rodar(ak, lake, ck, tmp_path / "o2", "c2") == {"ATK.A": "JA_REGISTRADO", "ATK.B": "JA_REGISTRADO"}
    # muda só a dependência: B tem o mesmo sha256, mas o fecho mudou e volta a compilar
    (ak / "ATK" / "A.lean").write_text("theorem a : True := by trivial\n")
    assert _rodar(ak, lake, ck, tmp_path / "o3", "c3") == {"ATK.A": "COMPILADO", "ATK.B": "COMPILADO"}

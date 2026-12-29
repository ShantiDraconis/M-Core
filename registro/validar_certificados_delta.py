"""Verify and reuse a pinned remote kernel audit without recompiling Lean."""
from pathlib import Path
import base64
import gzip
import hashlib
import json

CERT = "registro/CERTIFICADOS_TESTES_DELTA_20261225.json"
IDS = ("T01", "T03", "T05", "T06", "T07", "T13", "T14", "T16", "T17", "T20", "T22")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def blob_sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def unpack(item):
    raw = gzip.decompress(base64.b64decode(item["data"], validate=True))
    if sha256(raw) != item["sha256"]:
        raise ValueError("Audit/provenance hash mismatch")
    return raw

def validate_payload(c):
    if c["build_rc"] != 0 or c["terminal_status"] != "OPEN_MATH; 0/7; no terminal promotion":
        raise ValueError("Invalid scope or build exit")
    p = json.loads(unpack(c["provenance"]))
    raw = unpack(c["audit"]).decode("utf-8")
    rows = {}
    for line in raw.splitlines():
        if not line.startswith("TEOREMA\t"):
            continue
        k, status, name, ax = line.split("\t")
        ax = [a.strip() for a in ax.strip("[]").split(",") if a.strip()]
        if status != "OK" or name in rows or not set(ax) <= ALLOWED:
            raise ValueError("Missing/invalid/duplicate kernel row " + name)
        rows[name] = ax
    if len(rows) != 16007 or len(p["files"]) != 909 or p["n_files"] != 909:
        raise ValueError("Unexpected audit scope")
    if p["mathlib_rev"] != c["mathlib"] or p["lean_toolchain"] != "leanprover/lean4:v" + c["lean"]:
        raise ValueError("Toolchain mismatch")
    if "RESUMO\tteoremas=16007\tok=16007\tproibidos=0\taxiomas_atk=0" not in raw:
        raise ValueError("Incorrect audit counters")
    if tuple(sorted(c["tests"])) != IDS:
        raise ValueError("Unexpected tests")
    for t in IDS:
        for w in c["tests"][t]["witnesses"]:
            path = w["path"].removeprefix("atk-kernel/")
            if p["files"].get(path) != w["sha256"] or rows.get(w["declaration"]) != w["axioms"]:
                raise ValueError("Witness does not match audit: " + w["declaration"])
    return p, rows

def contains_refuted(x, id):
    if isinstance(x, dict):
        if x.get("id") == id and x.get("estado") == "REFUTED":
            return True
        return any(contains_refuted(v, id) for v in x.values())
    if isinstance(x, list):
        return any(contains_refuted(v, id) for v in x)
    return False

def validate_checkout(root, c, p):
    root = Path(root)
    k = root / "atk-kernel"
    actual_atk_lean = {str(f.relative_to(k)) for f in (k / "ATK").rglob("*.lean")}
    expected_atk_lean = {x for x in p["files"] if x.startswith("ATK/")}
    if actual_atk_lean != expected_atk_lean:
        raise ValueError("Lean source set changed")
    for f, sha in p["files"].items():
        if sha256((k / f).read_bytes()) != sha:
            raise ValueError("Source changed: " + f)
    for f, sha in c["git_pins"].items():
        if blob_sha((k / f).read_bytes()) != sha:
            raise ValueError("Dependency/entry point changed: " + f)
    t = c["tests"]["T17"]
    d = (root / t["registry_file"]).read_bytes()
    if blob_sha(d) != t["registry_git_blob"] or not contains_refuted(json.loads(d), t["registry_id"]):
        raise ValueError("Refutation register changed")
    return True

def criteria_from_certificate(c):
    out = {}
    for t, entry in c["tests"].items():
        ev = [w["declaration"] + " : " + w["type"] for w in entry["witnesses"]]
        if t == "T03":
            ev += ["909 arquivos congelados; 16.007 declarações OK; zero axiomas proibidos; build_rc=0"]
        if t == "T17":
            ev += ["refutação auxiliar registrada: " + entry["registry_id"]]
        ev += ["certificado " + CERT, "SHA auditado " + c["audited_sha"], entry["scope"]]
        out[t] = ("VERIFIED", ev, "nada no escopo deste testemunho; FINAL_ROOT não promovido")
    return out

def criteria_for_repo(root):
    root = Path(root)
    path = root / CERT
    if not path.is_file():
        return {}
    try:
        c = json.loads(path.read_text(encoding="utf-8"))
        p, _ = validate_payload(c)
        validate_checkout(root, c, p)
        return criteria_from_certificate(c)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return {t: ("VERIFICATION_REQUIRED", ["certificado histórico preservado: " + CERT],
                    "revalidar delta: " + str(exc)) for t in IDS}

if __name__ == "__main__":
    from sys import argv
    root = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent.parent
    result = criteria_for_repo(root)
    print(json.dumps(result, ensure_ascii=False, indent=1))
    raise SystemExit(0 if result and all(v[0] == "VERIFIED" for v in result.values()) else 1)

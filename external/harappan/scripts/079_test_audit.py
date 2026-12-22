import ast, pathlib, subprocess, sys, tempfile
validator = pathlib.Path(__file__).with_name("078_validate_axioms.py")
tree = ast.parse(validator.read_text())
names = next(ast.literal_eval(n.value.args[0]) for n in tree.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "expected" for t in n.targets))
lines = [f"'{n}' does not depend on any axioms" for n in names]
cases = {
 "complete": (lines, True),
 "missing": (lines[:-1], False),
 "duplicate": (lines + lines[:1], False),
 "unexpected": (lines + ["'Unknown' does not depend on any axioms"], False),
 "sorry": (lines[1:] + [f"'{names[0]}' depends on axioms: [sorryAx]"], False),
 "custom": (lines[1:] + [f"'{names[0]}' depends on axioms: [customAxiom]"], False),
 "allowed": (lines[1:] + [f"'{names[0]}' depends on axioms: [propext, Quot.sound]"], True),
 "empty": ([], False),
}
with tempfile.TemporaryDirectory() as d:
 for name, (data, success) in cases.items():
    log = pathlib.Path(d)/"audit.log"
    log.write_text("\n".join(data))
    run = subprocess.run([sys.executable, str(validator), str(log)], capture_output=True)
    assert (run.returncode == 0) == success, name
    print(name, "PASS")

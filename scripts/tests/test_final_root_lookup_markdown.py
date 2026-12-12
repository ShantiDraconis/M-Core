import json, sqlite3, subprocess, sys, tempfile
from pathlib import Path
root = Path(sys.argv[1])
with tempfile.TemporaryDirectory() as run:
    db = Path(run) / 'records.sqlite'
    result = subprocess.run([sys.executable, str(root/'scripts/final_root_lookup.py'), '--build', '--db', str(db)], capture_output=True, text=True, cwd=root)
    assert result.returncode == 0, result.stderr
    with sqlite3.connect(db) as conn:
        master = json.loads((root / "docs/FINAL_ROOT_RECOVERY_INDEX.json").read_text())
        expected = master["branch_entries"]
        branches = [(origin, json.loads(body)["branch"]) for origin, body in
                    conn.execute("SELECT origin,body FROM records WHERE kind = 'branch'")]
        assert len(branches) == len(set(branches)) == expected, (len(branches), expected)
        rows = conn.execute("SELECT origin,body FROM records WHERE kind = ?", ("beal_producer_construction_012_unverified",)).fetchall()
    assert len(rows)==1, rows
    assert rows[0][0] == 'FINAL_ROOT_BEAL_PRODUCER_CONSTRUCTION_012.md', rows[0][0]
    assert rows[0][1].startswith('# Beal producer construction'), 'Markdown body not preserved'
print('INDEX_MARKDOWN_REGRESSION=PASS')

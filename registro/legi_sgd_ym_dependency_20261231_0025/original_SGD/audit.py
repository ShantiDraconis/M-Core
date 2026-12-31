import json
from pathlib import Path
p=Path(__file__).parent
nodes=json.loads((p/'routes.json').read_text())
by={n['id']:n for n in nodes}
assert len(by)==len(nodes)
seen=set(); active=set()
def visit(k):
    assert k in by, k
    assert k not in active, f'cycle: {k}'
    if k in seen:return
    active.add(k)
    for d in by[k]['deps']:visit(d)
    active.remove(k);seen.add(k)
for k in by:visit(k)
assert all(n['status']=='open' for n in nodes)
print(f'{len(nodes)} open nodes; DAG validated; no proof certification')

"""A07/A08: preflight for a trusted, complete dependency inventory."""
import hashlib, json
from pathlib import PurePosixPath

def preflight(target, roots, inventory, forbidden=()):
    visiting, done = set(), set()
    def visit(node):
        if node == target or node in visiting: raise PermissionError('circular dependency: '+node)
        if node in done: return
        if node in forbidden or node not in inventory: raise PermissionError('forbidden or unknown: '+node)
        row=inventory[node]; path=PurePosixPath(row['path'])
        if path.is_absolute() or '..' in path.parts or any(p.casefold() in {'contaminated','quarantine'} for p in path.parts): raise PermissionError('unsafe path')
        if row.get('status') != 'GREEN' or row.get('axioms_ok') is not True: raise PermissionError('uncertified dependency')
        digest=row.get('sha256','')
        if len(digest)!=64 or any(c not in '0123456789abcdef' for c in digest): raise PermissionError('invalid digest')
        if not isinstance(row.get('deps'),list): raise PermissionError('missing dependency list')
        visiting.add(node)
        for dep in row['deps']: visit(dep)
        visiting.remove(node); done.add(node)
    for root in roots: visit(root)
    manifest={'target':target,'roots':sorted(set(roots)),'closure':{n:inventory[n] for n in sorted(done)}}
    return manifest,hashlib.sha256(json.dumps(manifest,sort_keys=True,separators=(',',':')).encode()).hexdigest()

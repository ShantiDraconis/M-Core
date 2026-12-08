"""A09 artifact ledger and A10 local replay preflight. Not a proof certifier."""
import hashlib, json, sqlite3, shutil
from pathlib import Path
from enforce import canonical, require

def digest(data): return hashlib.sha256(data).hexdigest()
class Ledger:
    def __init__(self, db, root):
        self.root=Path(root).resolve(); self.db=sqlite3.connect(db)
        self.db.execute('CREATE TABLE IF NOT EXISTS evidence (id TEXT PRIMARY KEY, manifest BLOB NOT NULL)')
    def artifact(self, name):
        p=self.root/name
        require(not Path(name).is_absolute() and '..' not in Path(name).parts)
        require(p.resolve().is_relative_to(self.root) and p.is_file() and not p.is_symlink())
        return digest(p.read_bytes())
    def register(self, claim, files):
        require(isinstance(claim,str) and bool(claim) and bool(files))
        m={'claim':claim,'files':{f:self.artifact(f) for f in sorted(set(files))}}
        b=canonical(m); key=digest(b)
        with self.db: self.db.execute('INSERT OR IGNORE INTO evidence VALUES (?,?)',(key,b))
        return key
    def verify(self,key):
        row=self.db.execute('SELECT manifest FROM evidence WHERE id=?',(key,)).fetchone()
        require(row is not None and digest(row[0])==key)
        m=json.loads(row[0]); require(all(self.artifact(f)==h for f,h in m['files'].items()))
        return m

def replay_preflight(ledger,key):
    m=ledger.verify(key)
    return {'manifest':key,'claim':m['claim'],'status':'READY_FOR_ISOLATED_BUILD' if shutil.which('lake') else 'TOOLCHAIN_MISSING','certified':False}

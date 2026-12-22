"""A29 candidate graph. Evidence integrity is not mathematical certification."""
import sqlite3
from enforce import require, canonical
from evidence import digest
from bridge_scope import PROBLEMS
class Graph:
 def __init__(self, db, ledger):
  self.db=sqlite3.connect(db); self.ledger=ledger
  self.db.executescript('CREATE TABLE IF NOT EXISTS nodes(id TEXT PRIMARY KEY, kind TEXT, statement TEXT, problem TEXT, evidence TEXT); CREATE TABLE IF NOT EXISTS edges(src TEXT,dst TEXT,PRIMARY KEY(src,dst)); CREATE TABLE IF NOT EXISTS revoked(id TEXT PRIMARY KEY);')
 def add(self,id,kind,statement,problem,evidence=None):
  require(kind in ('math','bridge') and problem in PROBLEMS and bool(id.strip()) and bool(statement.strip()))
  if evidence: require(self.ledger.verify(evidence)['claim']==statement)
  with self.db: self.db.execute('INSERT INTO nodes VALUES(?,?,?,?,?)',(id,kind,statement,problem,evidence))
 def node(self,id):
  r=self.db.execute('SELECT * FROM nodes WHERE id=?',(id,)).fetchone(); require(r is not None); return r
 def reachable(self,id,reverse=False):
  seen=set(); todo=[id]; a,b=('dst','src') if reverse else ('src','dst')
  while todo:
   x=todo.pop()
   for (y,) in self.db.execute(f'SELECT {b} FROM edges WHERE {a}=?',(x,)):
    if y not in seen: seen.add(y); todo.append(y)
  return seen
 def depend(self,src,dst):
  self.node(src); self.node(dst); require(src!=dst and src not in self.reachable(dst))
  with self.db: self.db.execute('INSERT INTO edges VALUES(?,?)',(src,dst))
 def revoke(self,id):
  self.node(id); affected={id}|self.reachable(id,True)
  with self.db: self.db.executemany('INSERT OR IGNORE INTO revoked VALUES(?)',[(x,) for x in affected])
  return affected
 def eligible(self,id):
  for x in {id}|self.reachable(id):
   r=self.node(x)
   if self.db.execute('SELECT 1 FROM revoked WHERE id=?',(x,)).fetchone() or not r[4]: return False
   try: require(self.ledger.verify(r[4])['claim']==r[2])
   except (PermissionError,OSError,ValueError): return False
  return True
 def gaps(self):
  return sorted(((id,len(self.reachable(id,True))) for (id,) in self.db.execute('SELECT id FROM nodes') if not self.eligible(id)),key=lambda x:(-x[1],x[0]))
 def closure(self,scope):
  require(set(scope)=={'math','bridge'})
  for k,ids in scope.items():
   require(isinstance(ids,list) and bool(ids) and len(set(ids))==len(ids))
   for id in ids: require(self.node(id)[1]==k)
  return dict(OPEN_MATH=True,CLOSED_MATH=False,OPEN_BRIDGE=True,CLOSED_BRIDGE=False,scope_hash=digest(canonical(scope)),reason='NO_TRUSTED_LEAN_CERTIFIER')

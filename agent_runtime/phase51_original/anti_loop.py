"""Persistent bounded routing; no mathematical verdicts."""
import sqlite3, hashlib, json
from enforce import require
class Budget:
 def __init__(self,path,per_route=3,routes=12,total=36,depth=8):
  require(all(type(x) is int and x>0 for x in (per_route,routes,total,depth)))
  self.limits=per_route,routes,total,depth
  self.db=sqlite3.connect(path,isolation_level=None)
  self.db.execute('CREATE TABLE IF NOT EXISTS budget(oid TEXT, cycle TEXT, route TEXT, fingerprint TEXT, PRIMARY KEY(oid,cycle,fingerprint))')
 def admit(self,oid,cycle,route,state,depth=0):
  fields={'statement','candidate','hypotheses','dependencies','toolchain','error','policy'}
  require(set(state)==fields and all(isinstance(x,str) and x for x in (oid,cycle,route)) and type(depth) is int and depth>=0)
  digest=hashlib.sha256(json.dumps(state,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()
  p,r,t,d=self.limits
  self.db.execute('BEGIN IMMEDIATE')
  try:
   rows=self.db.execute('SELECT route,fingerprint FROM budget WHERE oid=? AND cycle=?',(oid,cycle)).fetchall()
   reason=next((reason for condition,reason in [(depth>d,'DEPTH'),(any(h==digest for _,h in rows),'REPEAT'),(len(rows)>=t,'TOTAL'),(sum(a==route for a,_ in rows)>=p,'ROUTE'),(route not in {a for a,_ in rows} and len({a for a,_ in rows})>=r,'ROUTES')] if condition),None)
   if reason is None: self.db.execute('INSERT INTO budget VALUES(?,?,?,?)',(oid,cycle,route,digest))
   self.db.commit()
   return {'action':'FINAL_ROOT_REVIEW' if reason else 'REPAIR_ALLOWED','reason':reason,'fingerprint':digest}
  except BaseException: self.db.rollback(); raise

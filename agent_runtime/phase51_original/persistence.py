"""A01/A02 local transactional prototype. No terminal state is restored as trusted."""
import sqlite3, hashlib, hmac, json
from enforce import Engine, canonical, require, POLICY, TERMINAL
class Store:
 def __init__(self,path,keys):
  self.keys=keys; self.db=sqlite3.connect(path,isolation_level=None)
  self.db.execute('PRAGMA journal_mode=WAL'); self.db.execute('PRAGMA synchronous=FULL')
  self.db.executescript('CREATE TABLE IF NOT EXISTS events(seq INTEGER PRIMARY KEY, body BLOB NOT NULL, mac TEXT NOT NULL); CREATE TABLE IF NOT EXISTS checkpoints(seq INTEGER PRIMARY KEY, body BLOB NOT NULL, mac TEXT NOT NULL);')
 def mac(self,role,body): return hmac.new(self.keys[role],body,'sha256').hexdigest()
 def replay(self):
  rows={}; prev=''; seq=0
  for n,body,mac in self.db.execute('SELECT seq,body,mac FROM events ORDER BY seq'):
   require(n==seq+1 and hmac.compare_digest(mac,self.mac('A01',body)))
   e=json.loads(body); require(e['prev']==prev and e['policy']==POLICY)
   old,rev=rows.get(e['id'],('UNEXPLORED',0)); require(e['revision']==rev and e['from']==old)
   rows[e['id']]=(e['to'],rev+1); prev=hashlib.sha256(body).hexdigest(); seq=n
  return rows,seq,prev
 def append(self,role,request,signature):
  require(role=='A01'); Engine(self.keys).verify(role,request,signature)
  self.db.execute('BEGIN IMMEDIATE')
  try:
   rows,seq,prev=self.replay(); old,rev=rows.get(request['id'],('UNEXPLORED',0))
   require(request['revision']==rev and request['policy']==POLICY)
   # Only initial route assignment is implemented; no simulated terminal certificates persisted.
   require(old=='UNEXPLORED' and request['to']=='ACTIVE')
   att=request['route']; Engine(self.keys).verify('FinalRoot',att,request['route_signature'])
   require(att=={'id':request['id'],'revision':rev,'policy':POLICY,'route':att['route']} and bool(att['route']))
   body=canonical(dict(request,prev=prev,**{'from':old})); self.db.execute('INSERT INTO events VALUES(?,?,?)',(seq+1,body,self.mac('A01',body))); self.db.commit()
  except BaseException: self.db.rollback(); raise
 def checkpoint(self,role,request,signature):
  require(role=='A02'); Engine(self.keys).verify(role,request,signature)
  self.db.execute('BEGIN IMMEDIATE')
  try:
   rows,seq,head=self.replay(); require(request=={'seq':seq,'head':head,'policy':POLICY})
   body=canonical(dict(request,rows=rows)); self.db.execute('INSERT INTO checkpoints VALUES(?,?,?)',(seq,body,self.mac('A02',body))); self.db.commit()
  except BaseException: self.db.rollback(); raise
 def recover(self):
  rows,seq,head=self.replay()
  for n,body,mac in self.db.execute('SELECT seq,body,mac FROM checkpoints'):
   require(n<=seq and hmac.compare_digest(mac,self.mac('A02',body)))
   c=json.loads(body); require(c['seq']==n and c['policy']==POLICY)
   event=self.db.execute('SELECT body FROM events WHERE seq=?',(n,)).fetchone()
   require(c['head']==(hashlib.sha256(event[0]).hexdigest() if event else ''))
  return {k:('QUARANTINED' if v[0] in TERMINAL else v[0],v[1]) for k,v in rows.items()}

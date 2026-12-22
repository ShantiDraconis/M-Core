"""Local A01-owned transactional routing service; no terminal certification."""
import sqlite3, hashlib, json
from enforce import Engine, canonical, require, POLICY
from repair import diagnose
TARGET={'E01':'TECH','E02':'A08','E03':'FORMALIZER','E04':'FORMALIZER','E05':'FORMALIZER','E06':'A04','E07':'A14','E08':'A15','E09':'A07','E10':'A07','E11':'A11+A24','E12':'A20','E13':'A21','E14':'A06+A08','E15':'A01+A02','E16':'FinalRoot'}
class Runtime:
 def __init__(self,path,keys):
  self.keys=keys; self.db=sqlite3.connect(path,isolation_level=None); self.db.execute('PRAGMA journal_mode=WAL')
  self.db.executescript('CREATE TABLE IF NOT EXISTS cycles(oid TEXT PRIMARY KEY,n INTEGER,context TEXT,stalled INTEGER,blocked INTEGER); CREATE TABLE IF NOT EXISTS attempts(oid TEXT,n INTEGER,route TEXT,fp TEXT,PRIMARY KEY(oid,n,fp)); CREATE TABLE IF NOT EXISTS queue(id INTEGER PRIMARY KEY,oid TEXT,target TEXT,code TEXT,status TEXT);')
 def verify(self,role,p,s): Engine(self.keys).verify(role,p,s)
 def open_cycle(self,role,p,s):
  require(role in ('FinalRoot','A05')); self.verify(role,p,s); require(p['policy']==POLICY)
  self.db.execute('BEGIN IMMEDIATE')
  try:
   row=self.db.execute('SELECT n,context,stalled,blocked FROM cycles WHERE oid=?',(p['oid'],)).fetchone(); n,ctx,stalled,blocked=row or (0,'',0,0)
   require(p['previous']==n and n<12 and not blocked and stalled<3 and bool(p['context']))
   self.db.execute('INSERT OR REPLACE INTO cycles VALUES(?,?,?,?,?)',(p['oid'],n+1,p['context'],stalled+int(n>0 and ctx==p['context']),0)); self.db.commit(); return n+1
  except BaseException: self.db.rollback(); raise
 def submit(self,p,s):
  self.verify('A04',p,s); require(p['policy']==POLICY and p['code'] in TARGET and 0<=p['depth']<=8)
  oid,n,code=p['oid'],p['cycle'],p['code']; self.db.execute('BEGIN IMMEDIATE')
  try:
   row=self.db.execute('SELECT n,blocked FROM cycles WHERE oid=?',(oid,)).fetchone(); require(row==(n,0))
   target=TARGET[code]; status='QUEUED'
   if code in ('E09','E10'):
    self.db.execute('UPDATE cycles SET blocked=1 WHERE oid=?',(oid,)); status='QUARANTINED'
   else:
    fp=hashlib.sha256(canonical(p['state'])).hexdigest(); rows=self.db.execute('SELECT route,fp FROM attempts WHERE oid=? AND n=?',(oid,n)).fetchall(); route=p['route']
    if any(h==fp for _,h in rows) or len(rows)>=36 or sum(r==route for r,_ in rows)>=3 or (route not in {r for r,_ in rows} and len({r for r,_ in rows})>=12): target='FinalRoot'; status='SUSPENDED'
    else: self.db.execute('INSERT INTO attempts VALUES(?,?,?,?)',(oid,n,route,fp))
   self.db.execute('INSERT INTO queue(oid,target,code,status) VALUES(?,?,?,?)',(oid,target,code,status)); self.db.commit(); return target,status
  except BaseException: self.db.rollback(); raise

def classify(log,returncode):
 d=diagnose(log,returncode)
 # Textual triage only; no inference of mathematical falsity.
 if 'circular dependency' in log.lower(): return 'E09'
 return {'ENVIRONMENT':'E01','CONTAMINATION':'E10','PROOF_GAP':'E07','FORMALIZATION':'E03','UNKNOWN':'E16'}[d['kind']]

def goal_hint(before,after):
 # Scheduling hint only, not validated mathematical progress.
 return after['goals']<before['goals'] or (after['goals']==before['goals'] and after['depth']<before['depth'])

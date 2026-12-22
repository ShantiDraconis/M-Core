#!/usr/bin/env python3
import csv, hashlib, json, subprocess, shutil
from pathlib import Path
import sympy as s
ROOT=Path(__file__).resolve().parents[1]
allrows=list(csv.DictReader((ROOT/'parameters_72.csv').open()))
openrows=list(csv.DictReader((ROOT/'parameters_44_open.csv').open()))
assert len(allrows)==72 and len(openrows)==44
assert len({(r['problem'],r['parameter']) for r in allrows})==72
assert {(r['problem'],r['parameter']) for r in openrows}.issubset({(r['problem'],r['parameter']) for r in allrows})
G=s.Matrix([[2,1],[1,2]]); b=s.Matrix([s.Rational(1,2)]*2)
D2=1-(b.T*G.inv()*b)[0]
t=s.symbols('t',real=True,nonnegative=True); f=3*s.exp(-2*t)+s.exp(-5*t)
tests={
 'gram_determinant':G.det()==3,
 'gram_eigenvalues':sorted(G.eigenvals())==[1,3],
 'gram_residual':D2==s.Rational(5,6),
 'gram_inverse_vector':G.inv()*b==s.Matrix([s.Rational(1,6)]*2),
 'rh_decrement':D2-s.Rational(7,12)==s.Rational(1,4),
 'ns_margin':1-s.Rational(1,4)-s.Rational(1,3)==s.Rational(5,12),
 'bsd_regulator':2*3-1**2==5,
 'ym_integral':s.integrate(f,(t,0,s.oo))==s.Rational(17,10),
 'ym_origin':f.subs(t,0)==4,
 'hodge_rank_example':s.Matrix.eye(2).rank()==s.Matrix([[1,0,2],[0,1,3]]).rank(),
 '72_unique_records':len(allrows)==72,
 '44_open_subset':len(openrows)==44,
}
assert all(tests.values())
lean=shutil.which('lake')
lean_result={'status':'NOT_RUN','reason':'lake unavailable'}
if lean:
 p=subprocess.run([lean,'env','lean','lean/ATK/VerifiedAuxiliary.lean'],cwd=ROOT,capture_output=True,text=True,timeout=180)
 lean_result={'status':'PASS' if p.returncode==0 else 'FAIL','returncode':p.returncode,'stdout':p.stdout[-5000:],'stderr':p.stderr[-5000:]}
manifest={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in ROOT.rglob('*') if p.is_file() and p.name not in ('run_result.json','manifest.json')}
report={'source_records':72,'open_records':44,'tests':tests,'passed':sum(tests.values()),'lean_kernel':lean_result,'new_universal_proofs':0,'OPEN_MATH':True,'CLOSED_MATH':False}
(ROOT/'run_result.json').write_text(json.dumps(report,indent=2,ensure_ascii=False))
(ROOT/'manifest.json').write_text(json.dumps(manifest,indent=2))
print(json.dumps({'passed':report['passed'],'total':len(tests),'lean':lean_result['status'],'records':72,'open':44}))
import pathlib,json,hashlib,shutil,subprocess,sys
root=pathlib.Path(__file__).resolve().parent
files=sorted(root.glob('ATK/**/*.lean'))
targets=json.loads((root/'targets.json').read_text())['targets']
assert len(targets)==11 and len({x['id'] for x in targets})==11
assert all((root/'ATK/TerminalChain'/f"{x['id']}.lean").exists() for x in targets)
assert all('sorry' not in p.read_text() and 'admit' not in p.read_text() for p in files)
report={'static_checks':'passed','lean_modules':len(files),'kernel':'not_run','terminal_witnesses':0,'sha256':{str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
if len(sys.argv)>1:
 repo=pathlib.Path(sys.argv[1]).resolve()
 if not shutil.which('lake'): raise SystemExit('lake unavailable')
 for p in files:
  dst=repo/p.relative_to(root)
  if dst.exists() and dst.read_bytes()!=p.read_bytes(): raise SystemExit(f'Conflict: {dst}')
  dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dst)
 run=subprocess.run(['lake','build','ATK.TerminalChain.Final','ATK.TerminalChain.KummerAlgebra'],cwd=repo,capture_output=True,text=True)
 report.update(kernel='passed' if run.returncode==0 else 'failed',build_exit=run.returncode,build_log=run.stdout+run.stderr)
(root/'replay.json').write_text(json.dumps(report,indent=2))
print(json.dumps(report,indent=2))

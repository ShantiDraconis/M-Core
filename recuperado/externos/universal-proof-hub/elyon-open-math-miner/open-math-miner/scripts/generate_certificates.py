#!/usr/bin/env python3
import hashlib, json, os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REG = ROOT / 'registry'
OUT = ROOT / 'certs' / 'current'
OUT.mkdir(parents=True, exist_ok=True)

sources = json.loads((REG/'sources.json').read_text())['sources']
certrefs = json.loads((REG/'certificates.json').read_text())['certificates']
obs = json.loads((REG/'open_math.json').read_text())['obligations']
targets = {t['id']: t for t in json.loads((REG/'producer_targets.json').read_text())['targets']}

run_id = os.getenv('GITHUB_RUN_ID', 'LOCAL')
head_sha = os.getenv('GITHUB_SHA', 'UNSET')

issued=[]
for o in obs:
    t=targets[o['id']]
    if o.get('state') == 'CLOSED_DIRECT_PRODUCER' and t.get('state') == 'PRODUCER_GREEN':
        cert={
          'schema':'elyon.open-math.certificate.v1',
          'certificate_id':f"CERT-{o['id']}",
          'kind':'DIRECT_PRODUCER_CLOSURE',
          'obligation':o['id'],
          'state':'GREEN_CERTIFIABLE',
          'empty_type':t['empty_type'],
          'inhabitant':t['minimal_inhabitant'],
          'exact_producer':t['exact_producer'],
          'producer_type':t['producer_type'],
          'producer_source':{
            'commit':t['producer_commit'],
            'run_id':t['producer_run'],
            'path':t['producer_path']
          },
          'miner':{'head_sha':head_sha,'run_id':run_id},
          'scope':'Closes only the named formal obligation; no unrelated open-problem endpoint is promoted.'
        }
        p=OUT/f"{o['id']}.json"
        p.write_text(json.dumps(cert,indent=2)+'\n')
        issued.append(p.name)
    else:
        cert={
          'schema':'elyon.open-math.boundary-certificate.v1',
          'certificate_id':f"BOUNDARY-{o['id']}",
          'kind':'OPEN_MATH_BOUNDARY',
          'obligation':o['id'],
          'state':t.get('state','OPEN_MATH'),
          'empty_type':t['empty_type'],
          'minimal_inhabitant':t['minimal_inhabitant'],
          'exact_producer':t['exact_producer'],
          'producer_type':t['producer_type'],
          'certified_inputs':t['certified_inputs'],
          'miner':{'head_sha':head_sha,'run_id':run_id},
          'scope':'Fail-closed boundary certificate. This is not a proof of the mathematical endpoint.'
        }
        if 'exact_failed_line' in t: cert['exact_failed_line']=t['exact_failed_line']
        if 'forbidden_shortcuts' in t: cert['forbidden_shortcuts']=t['forbidden_shortcuts']
        p=OUT/f"{o['id']}.json"
        p.write_text(json.dumps(cert,indent=2)+'\n')
        issued.append(p.name)

manifest={
 'schema':'elyon.open-math.certificate-manifest.v1',
 'head_sha':head_sha,
 'run_id':run_id,
 'policy':'PRODUCER_FIRST_NO_SCAFFOLD_ESCAPE',
 'source_count':len(sources),
 'imported_certificate_refs':len(certrefs),
 'issued_files':sorted(issued),
 'green_direct_closures':[o['id'] for o in obs if o.get('state')=='CLOSED_DIRECT_PRODUCER'],
 'open_boundaries':[o['id'] for o in obs if o.get('state')!='CLOSED_DIRECT_PRODUCER'],
 'final_proof_promoted':False
}
(OUT/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')

files=sorted(p for p in OUT.glob('*.json'))
lines=[]
for p in files:
    h=hashlib.sha256(p.read_bytes()).hexdigest()
    lines.append(f"{h}  {p.name}")
(OUT/'SHA256SUMS').write_text('\n'.join(lines)+'\n')
print(json.dumps(manifest,indent=2))

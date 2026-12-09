import fs from 'node:fs';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
const dir='/data/formal/synthesis';fs.mkdirSync(dir,{recursive:true});
const goals=[{id:'residue_sum',statement:'(a b : Nat) (ha : a % 8 = 1) (hb : b % 8 = 1) : (a + b) % 8 = 2'},{id:'residue_exclusion',statement:'(a b c : Nat) (ha : a % 8 = 1) (hb : b % 8 = 1) (hc : c % 8 = 1) : a + b ≠ c'}];
const strategies=['omega','simp_all','decide'];
for(const g of goals){
 const attempts=[];let verified=false;
 for(const tactic of strategies){
  const source='import Lean\nnamespace MCoreSynthesis\ntheorem '+g.id+' '+g.statement+' := by '+tactic+'\n#print axioms '+g.id+'\nend MCoreSynthesis\n';
  const file=dir+'/'+g.id+'_'+tactic+'.lean';fs.writeFileSync(file,source);
  const r=spawnSync('lean',[file],{encoding:'utf8',timeout:30000,maxBuffer:1048576});
  const log=(r.stdout||'')+(r.stderr||'');fs.writeFileSync(file+'.log',log);
  const match=log.match(/depends on axioms: \[([^\]]*)\]/);
  const allowed=match&&match[1].split(',').map(x=>x.trim()).filter(Boolean).every(x=>['propext','Quot.sound','Classical.choice'].includes(x));
  verified=r.status===0&&!r.error&&!/sorryAx|warning:|error:/.test(log)&&Boolean(allowed||log.includes('does not depend on any axioms'));
  attempts.push({tactic,verified,exit:r.status,sha256:createHash('sha256').update(source).digest('hex'),file});
  if(verified)break;
 }
 const report={id:g.id,statement:g.statement,verified,attempts,terminal_certificate:false};fs.writeFileSync(dir+'/'+g.id+'.json',JSON.stringify(report,null,2));console.log(JSON.stringify(report));
}

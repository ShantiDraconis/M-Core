import {mkdirSync,writeFileSync,readFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
const dir='/data/formal/a56';mkdirSync(dir,{recursive:true});
const jobs=JSON.parse(readFileSync(process.argv[2],'utf8'));
for(const j of jobs){
 const id=createHash('sha256').update(JSON.stringify(j)).digest('hex');
 const out=dir+'/'+id;mkdirSync(out,{recursive:true});
 const attempts=[];let verified=false;
 for(const tactic of ['exact?','solve_by_elim','omega','aesop','simp_all','intro a b h; exact sub_eq_zero.mp h','intro a b h; linarith']){
  const source=j.imports.map(m=>'import '+m).join('\n')+'\ntheorem a56_candidate : '+j.target+' := by\n  '+tactic+'\n#print axioms a56_candidate\n';
  const file=out+'/'+tactic.replace(/[^a-z_]/g,'')+'.lean';writeFileSync(file,source);
  const r=spawnSync('lake',['env','lean',file],{cwd:j.cwd,encoding:'utf8',timeout:90000,maxBuffer:4194304});
  const log=(r.stdout||'')+'\n'+(r.stderr||'');writeFileSync(file+'.log',log);
  const ax=log.match(/depends on axioms: \[([^\]]*)\]/);
  const clean=log.includes('does not depend on any axioms')||(ax&&ax[1].split(',').every(x=>['propext','Classical.choice','Quot.sound'].includes(x.trim())));
  verified=r.status===0&&!!clean&&!/sorryAx|warning:|error:/.test(log);
  attempts.push({tactic,exit:r.status,verified,sourceHash:createHash('sha256').update(source).digest('hex')});
  if(verified)break;
 }
 const report={id,target:j.target,attempts,verified,certificate:false,independentReproduction:false};
 writeFileSync(out+'/report.json',JSON.stringify(report,null,2));console.log(JSON.stringify({event:'A56_RESULT',...report}));
}

import {spawnSync} from 'node:child_process';
import {mkdirSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const dir='/data/formal/terminal-search';mkdirSync(dir,{recursive:true});
const goals=[{id:'rh_o1',imports:'ATK.LeisDeGanho',statement:'Filter.Tendsto ATK.Conditional.Riemann.DN Filter.atTop (nhds 0)'},{id:'rh_terminal',imports:'ATK.BaezDuarteBridge',statement:'RiemannHypothesis'}];
for(const g of goals){
 const results=[];
 for(const tactic of ['exact?','apply?','solve_by_elim','aesop']){
  const source='import '+g.imports+'\nopen Filter Topology\ntheorem candidate : '+g.statement+' := by\n  '+tactic+'\n#print axioms candidate\n';
  const file=dir+'/'+g.id+'-'+tactic.replace(/[^a-z]/g,'')+'.lean';
  writeFileSync(file,source);
  const r=spawnSync('lake',['env','lean',file],{cwd:'/app/atk-kernel',encoding:'utf8',timeout:90000,maxBuffer:4194304});
  const log=(r.stdout||'')+(r.stderr||'');
  const ax=log.match(/'candidate' depends on axioms: \[([^\]]*)\]/);
  const allowed=ax?ax[1].split(',').every(a=>['propext','Classical.choice','Quot.sound'].includes(a.trim())):log.includes("'candidate' does not depend on any axioms");
  const verified=r.status===0&&allowed&&!/sorryAx|error:|warning:/.test(log);
  const result={goal:g.id,tactic,verified,exit:r.status,sha256:createHash('sha256').update(source).digest('hex'),terminal_certificate:false};
  writeFileSync(file+'.log',log);results.push(result);console.log(JSON.stringify(result));
  if(verified)break;
 }
 writeFileSync(dir+'/'+g.id+'.json',JSON.stringify(results,null,2));
}

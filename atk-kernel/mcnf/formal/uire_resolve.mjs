import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
const dir='/data/formal/cognitive',out=dir+'/resolution-attempts';mkdirSync(out,{recursive:true});
const rows=JSON.parse(readFileSync(dir+'/uire-classified.json','utf8'));
const holes=rows.filter(r=>r.classification==='PROOF_HOLE_CANDIDATE');
let attempts=0,candidates=0;
for(const r of holes){for(const tactic of ['exact?','solve_by_elim','omega','aesop']){const lines=readFileSync('/app/'+r.path,'utf8').split('\n'),i=r.line-1,j=r.column-1;const token=lines[i].slice(j,j+r.family.length);if(!['sorry','admit'].includes(token))continue;
lines[i]=lines[i].slice(0,j)+'(by '+tactic+')'+lines[i].slice(j+token.length);
const file=out+'/'+r.index+'-'+tactic.replace('?','q')+'.lean';writeFileSync(file,lines.join('\n'));
const cwd=r.path.startsWith('atk-kernel/')?'/app/atk-kernel':'/app';
const result=spawnSync('lake',['env','lean',file],{cwd,encoding:'utf8',timeout:60000,maxBuffer:2097152,env:{...process.env,LEAN_NUM_THREADS:'1'}});
const log=(result.stdout||'')+'\n'+(result.stderr||'');const candidate=result.status===0&&!/sorry|admit|error:|warning:/i.test(log);attempts++;if(candidate)candidates++;
writeFileSync(file+'.json',JSON.stringify({index:r.index,tactic,exit:result.status,log,candidate,verified:false,terminal_certificate:false}));if(candidate)break;}}
console.log(JSON.stringify({event:'A53_RESOLUTION_EXECUTION',eligible:holes.length,attempts,candidates,terminal_certificate:false}));

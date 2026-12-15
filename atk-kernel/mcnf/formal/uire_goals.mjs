import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
const dir='/data/formal/cognitive',out=dir+'/goals';mkdirSync(out,{recursive:true});
const rows=JSON.parse(readFileSync(dir+'/uire-classified.json','utf8'));
const holes=rows.filter(r=>r.classification==='PROOF_HOLE_CANDIDATE');
let extracted=0;
console.log(JSON.stringify({event:'A53_UIRE_GOAL_QUEUE',targets:holes.map(r=>({index:r.index,path:r.path,line:r.line,declaration:r.declaration})),terminal_certificate:false}));
for(const r of holes){const lines=readFileSync('/app/'+r.path,'utf8').split('\n');const i=r.line-1,j=r.column-1;const token=lines[i].slice(j,j+r.family.length);if(!['sorry','admit'].includes(token))continue;
lines[i]=lines[i].slice(0,j)+'(by trace_state; sorry)'+lines[i].slice(j+token.length);
const file=out+'/'+r.index+'.lean';writeFileSync(file,lines.join('\n'));
const cwd=r.path.startsWith('atk-kernel/')?'/app/atk-kernel':'/app';
const result=spawnSync('lake',['env','lean',file],{cwd,encoding:'utf8',timeout:60000,maxBuffer:2097152,env:{...process.env,LEAN_NUM_THREADS:'1'}});
const diagnostic=(result.stdout||'')+'\n'+(result.stderr||'');const candidate=diagnostic.includes('⊢');if(candidate)extracted++;
writeFileSync(out+'/'+r.index+'.json',JSON.stringify({index:r.index,path:r.path,line:r.line,diagnostic,goalCandidate:candidate,exit:result.status,verified:false,terminal_certificate:false}));
}
console.log(JSON.stringify({event:'A53_UIRE_GOAL_EXTRACTION',eligible:holes.length,extracted,terminal_certificate:false}));

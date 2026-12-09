import {readFileSync,writeFileSync,readdirSync,mkdirSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
const dir='/data/formal/cognitive',out=dir+'/resolution';mkdirSync(out,{recursive:true});
const rows=JSON.parse(readFileSync(dir+'/uire-classified.json','utf8'));
let attempted=0,candidates=0;
for(const r of rows.filter(x=>x.classification==='PROOF_HOLE_CANDIDATE')){
const src=readFileSync('/app/'+r.path,'utf8'),lines=src.split('\n'),i=r.line-1,j=r.column-1,token=lines[i].slice(j,j+r.family.length);
if(!['sorry','admit'].includes(token))continue;
const cwd=r.path.startsWith('atk-kernel/')?'/app/atk-kernel':'/app';
for(const tactic of ['exact?','solve_by_elim','omega','aesop']){
const copy=[...lines];copy[i]=copy[i].slice(0,j)+'(by '+tactic+')'+copy[i].slice(j+token.length);
const text=copy.join('\n'),id=createHash('sha256').update(text).digest('hex'),file=out+'/'+id+'.lean';writeFileSync(file,text);
const run=spawnSync('lake',['env','lean',file],{cwd,encoding:'utf8',timeout:60000,maxBuffer:2097152,env:{...process.env,LEAN_NUM_THREADS:'1'}});
const log=(run.stdout||'')+'\n'+(run.stderr||'');const candidate=run.status===0&&!/sorry|admit|error:|warning:/i.test(log);attempted++;if(candidate)candidates++;
writeFileSync(out+'/'+id+'.json',JSON.stringify({index:r.index,path:r.path,tactic,sourceSha256:id,exit:run.status,log,candidate,verified:false,terminal_certificate:false}));
if(candidate)break;
}}
console.log(JSON.stringify({event:'A53_UIRE_RESOLUTION_SEARCH',attempted,candidates,verified:0,terminal_certificate:false}));

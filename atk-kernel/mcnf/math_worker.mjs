#!/usr/bin/env node
import {readFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
const packet=JSON.parse(readFileSync(0,'utf8'));
const results=[];
for(const task of packet.tasks||[]){
 const line=task.line;
 const args=line==='MCNF'?['root','all']:['delegate',line];
 const r=spawnSync(process.execPath,['atk-kernel/mcnf/shanti_director.mjs',...args],{encoding:'utf8',maxBuffer:16*1024*1024});
 let evidence=null;try{evidence=JSON.parse(r.stdout);}catch{}
 results.push({id:task.id,line,state:'OPEN',evidence,diagnostic:r.stderr||null,first_unresolved_step:'Construct and independently verify a proof term for the exact obligation',proof_verified:false});
}
console.log(JSON.stringify({agent:packet.id,results,certificate_issued:false,scope:'Obligation extraction only; no mathematical proof synthesis'}));

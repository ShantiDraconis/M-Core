import {readFileSync,writeFileSync} from 'node:fs';
const dir='/data/formal/cognitive';const source=readFileSync('/app/lean/MCore/FinalProofRegistry.lean','utf8');
const domains=['RH','GRH','NS','YM','Hodge','BSD','PNP','Beal','MCNF','ATK','Poincare'];writeFileSync(dir+'/terminal-research-queue.json',JSON.stringify(domains.map(domain=>({domain,status:'OPEN',required:['exact_statement','dependency_graph','unconditional_proof','axiom_audit','independent_reproduction'],certificate:false})),null,2));
const targets=source.split('\n').filter(l=>/terminal\s*:=|\.openMath/.test(l));writeFileSync(dir+'/implicit-terminal-obligations.json',JSON.stringify({source:'lean/MCore/FinalProofRegistry.lean',targets,agent:'A55',status:'OPEN',verified:false},null,2));console.log(JSON.stringify({event:'A55_IMPLICIT_TERMINAL_SCAN',candidateLines:targets.length,terminal_certificate:false}));

const map={riemann:'RH',beal:'Beal',navierStokes:'NS',hodge:'Hodge',pVsNP:'PNP',bsd:'BSD',yangMills:'YM'};
const records=[...source.matchAll(/\{ slot := \.(\w+)\s+sourceRepo := "([^"]+)"\s+sourceRef := "([^"]+)"\s+terminal := "([^"]+)"\s+state := \.(\w+)\s*\}/g)].map(m=>({domain:map[m[1]],repo:m[2],ref:m[3],targetDescription:m[4],registryState:m[5],status:'TARGET_DESCRIPTION_REQUIRES_ELABORATION',certificate:false}));
if(records.length!==7)throw new Error('Unexpected legacy registry coverage');
for(const domain of ['GRH','MCNF','ATK','Poincare'])records.push({domain,status:'EXACT_TARGET_REQUIRED',certificate:false});
writeFileSync(dir+'/terminal-research-queue.json',JSON.stringify(records,null,2));console.log(JSON.stringify({event:'A55_PINNED_TARGETS',registered:records.length,pinned:7,exactTargetRequired:4,terminal_certificate:false}));

import {readFileSync,writeFileSync} from 'node:fs';
const dir='/data/formal/cognitive',rows=JSON.parse(readFileSync(dir+'/uire-classified.json','utf8'));
const tasks=rows.filter(r=>['TYPED_EXPRESSION_REQUIRES_ELABORATION','PROOF_HOLE_CANDIDATE'].includes(r.classification)).map(r=>({index:r.index,family:r.family,path:r.path,line:r.line,context:r.context,requiredKnowledge:r.requiredKnowledge,candidateSources:r.candidateSources,agents:['A53:I02','A53:I04','A29:B02','A29:B12','A14','A15','A27','A08','A06'],status:'QUEUED_NOT_EXECUTED',certificate:false}));
writeFileSync(dir+'/resolution-dispatch.json',JSON.stringify(tasks,null,2));console.log(JSON.stringify({event:'A53_RESOLUTION_DISPATCH',queued:tasks.length,executed:0,terminal_certificate:false}));

import {readFileSync,writeFileSync} from 'node:fs';
const dir='/data/formal/cognitive';const source=readFileSync('/app/lean/MCore/FinalProofRegistry.lean','utf8');
const targets=source.split('\n').filter(l=>/terminal\s*:=|\.openMath/.test(l));writeFileSync(dir+'/implicit-terminal-obligations.json',JSON.stringify({source:'lean/MCore/FinalProofRegistry.lean',targets,agent:'A55',status:'OPEN',verified:false},null,2));console.log(JSON.stringify({event:'A55_IMPLICIT_TERMINAL_SCAN',candidateLines:targets.length,terminal_certificate:false}));

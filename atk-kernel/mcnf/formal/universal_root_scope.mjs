import {readFileSync,mkdirSync,writeFileSync} from 'node:fs';
const p=JSON.parse(readFileSync('atk-kernel/mcnf/formal/universal_constitution.json','utf8'));
mkdirSync('/data/formal/final-root',{recursive:true});
writeFileSync('/data/formal/final-root/constitution.json',JSON.stringify(p,null,2));
console.log(JSON.stringify({event:'UNIVERSAL_ROOT_SCOPE',...p.current,required:p.required,families:p.families}));

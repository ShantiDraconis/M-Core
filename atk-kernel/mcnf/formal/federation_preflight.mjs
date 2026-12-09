import {readFileSync} from 'node:fs';
const p=JSON.parse(readFileSync(process.argv[2],'utf8'));
const allowed=new Set(['public','private']);
const rows=p.sources||[];
for(const s of rows){
 if(!allowed.has(s.visibility)||!/^([a-f0-9]{40})$/.test(s.ref||''))throw Error('Invalid source metadata');
}
const privateCount=rows.filter(s=>s.visibility==='private').length;
if(privateCount && process.env.FEDERATION_ISOLATED!=='1')throw Error('Private execution denied');
console.log(JSON.stringify({event:'FEDERATION_PREFLIGHT',publicCount:rows.length-privateCount,privateCount,terminal_certificate:false}));

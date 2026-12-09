import fs from 'node:fs';
import path from 'node:path';
const root=process.argv[2]||'.', out=process.argv[3]||'/data/formal/inventory-scan.json';
const inv=JSON.parse(fs.readFileSync(path.join(root,'atk-kernel/mcnf/formal/lean_inventory.json'),'utf8'));
const rows=inv.files.map(f=>{
 if(f.state!=='UNREVIEWED')return f;
 const p=path.join(root,f.path);
 if(!fs.existsSync(p))return {...f,state:'MISSING_SOURCE'};
 const s=fs.readFileSync(p,'utf8');
 return {...f,state:'LEXICAL_REVIEW_ONLY',imports:[...s.matchAll(/^\s*import\s+([^\n]+)/gm)].map(m=>m[1].trim()),declarations:[...s.matchAll(/^\s*(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|axiom|def|opaque|instance|structure|class|inductive)\s+([^\s(:{]+)/gm)].map(m=>({kind:m[1],name:m[2],line:s.slice(0,m.index).split('\n').length})),flags:[...s.matchAll(/\b(sorry|admit|sorryAx|axiom)\b/g)].map(m=>({token:m[1],line:s.slice(0,m.index).split('\n').length}))};
});
fs.mkdirSync(path.dirname(out),{recursive:true});fs.writeFileSync(out,JSON.stringify({source_commit:inv.source_commit,scope:'lexical candidates only; comments and multiline syntax may affect results',rows},null,2));console.log(JSON.stringify({files:rows.length,scanned:rows.filter(x=>x.state==='LEXICAL_REVIEW_ONLY').length,missing:rows.filter(x=>x.state==='MISSING_SOURCE').length,declarations:rows.reduce((n,x)=>n+(x.declarations?.length||0),0),certificate:false}));

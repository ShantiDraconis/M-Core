import fs from 'node:fs';
const base='/data/formal';
const scan=JSON.parse(fs.readFileSync(base+'/inventory-scan.json','utf8'));
const rows=scan.rows.filter(r=>r.state==='LEXICAL_REVIEW_ONLY');
const index=new Map();
for(const r of rows){const parts=r.path.replace(/\.lean$/,'').split('/');for(let i=0;i<parts.length;i++){const name=parts.slice(i).join('.');if(!index.has(name))index.set(name,[]);index.get(name).push(r.path);}}
const edges=[],unresolved=[],ambiguous=[],review=[];
for(const r of rows){for(const line of r.imports){for(const name of line.split(/\s+/)){if(!/^[A-Za-z_][\w.]*$/.test(name))continue;const matches=index.get(name)||[];if(matches.length===1)edges.push({from:r.path,to:matches[0],module:name});else if(matches.length>1)ambiguous.push({from:r.path,module:name,candidates:matches});else unresolved.push({from:r.path,module:name});}}if(r.flags.length)review.push({path:r.path,flags:r.flags});}
const result={source_commit:scan.source_commit,scope:'candidate module imports only, not theorem dependencies',edges,unresolved,ambiguous,review,certificate:false};
fs.writeFileSync(base+'/dependency-candidates.json',JSON.stringify(result,null,2));
console.log(JSON.stringify({candidate_edges:edges.length,unresolved_imports:unresolved.length,ambiguous_imports:ambiguous.length,flagged_files:review.length,certificate:false}));

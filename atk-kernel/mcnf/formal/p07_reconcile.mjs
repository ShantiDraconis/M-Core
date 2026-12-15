import {readFileSync,writeFileSync} from 'node:fs';
const dir='/data/formal/cognitive';
const rows=JSON.parse(readFileSync(dir+'/uire-classified.json','utf8')).filter(r=>r.classification==='TYPED_EXPRESSION_REQUIRES_ELABORATION');
const groups={};
for(const r of rows){groups[r.path]=(groups[r.path]||0)+1;}
const instrumentation=rows.filter(r=>/^atk-kernel\/mcnf\/formal\/P04(?:Pilot|Group\d+)\.lean$/.test(r.path));
const report={total:rows.length,baselineReported:507,delta:rows.length-507,instrumentationCount:instrumentation.length,instrumentation,byPath:groups,reconciled:false,reason:'Historical occurrence manifest required for exact identity comparison; no automatic exclusion.'};
writeFileSync(dir+'/p07-reconciliation.json',JSON.stringify(report,null,2));
console.log(JSON.stringify({event:'P07_INVENTORY_RECONCILIATION',total:report.total,delta:report.delta,instrumentation:instrumentation.map(r=>({path:r.path,line:r.line,column:r.column,family:r.family,index:r.index})),reconciled:false}));

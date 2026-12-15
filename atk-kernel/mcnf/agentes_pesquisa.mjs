import {readFileSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
const requirements={
  "enunciadoFixado": "Fixar alvo exato, versão e tipo elaborado; hash textual não basta.",
  "semHipoteses": "Examinar hipóteses extras não descarregadas, preservando os quantificadores do alvo.",
  "quantificadores": "Comparar escopos e tipos elaborados; QDC sintático é triagem, não equivalência lógica.",
  "dominio": "Checar objetos genuínos, medida, fronteiras, integrabilidade e condições laterais.",
  "dependenciasProvadas": "Auditar dependências transitivas efetivamente utilizadas, não todas as rotas históricas.",
  "semCircularidade": "Verificar DAG de provas e hipóteses equivalentes ao alvo; imports sozinhos não bastam.",
  "teoremaDeclarado": "Localizar declaração qualificada e artefato exato.",
  "compila": "Exigir execução Lean real com toolchain e dependências fixadas, código de saída e log.",
  "axiomasPadrao": "Auditar collectAxioms transitivo e lista permitida.",
  "semSorryAxiom": "Excluir sorryAx e axiomas não autorizados nas dependências; scanner é auxiliar.",
  "tipoOficial": "Comparar tipo elaborado com alvo fixo ou demonstrar equivalência fiel.",
  "ligacaoFechada": "Demonstrar correspondência com objetos genuínos; rejeitar modelos vazios.",
  "fidelidadeSemantica": "Revisar matematicamente o enunciado original e o alcance; separar BSD posto e refinado.",
  "auditorRecalculou": "Verificar execução fresca, hashes de fontes, dependências e logs; não confiar em TSV antigo."
};
const workflow={
  "coordenador": "Distribuir tarefas e registrar tentativas; nunca declarar resultado.",
  "lacunas": "Formalizar cada lacuna como proposição tipada, com domínio, hipóteses e dependências explícitas.",
  "propositor": "Propor rotas suficientes alternativas com justificativa e condições de transferência.",
  "pontes": "Demonstrar P→C ou equivalência, sem assumir C; distinguir ponte e premissa.",
  "modelos": "Construir objetos genuínos e ligações; registrar lacunas reais sem substitutos triviais.",
  "demonstrador": "Construir argumento matemático material; se falhar, registrar a primeira inferência não demonstrada.",
  "adversario": "Buscar contraexemplos, circularidade, erros de escala, limites e quantificadores.",
  "formalizador": "Escrever prova Lean da derivação, reportar compilação somente se realmente executada.",
  "fechador_produtor": "Compor evidência P e ponte P→C, ou aceitar prova direta de C; manter pendente se faltar evidência.",
  "fechador_prova": "Integrar demonstração e dependências, preparar candidato terminal exato sem marcar status.",
  "revisor_a": "Revisar cada inferência e dependência de modo independente do autor.",
  "revisor_b": "Revisar fidelidade, generalidade e hipóteses sem reutilizar o parecer A.",
  "jornal": "Editor interno: preparar artigo, fontes, histórico, pareceres e correções; não simular aceitação externa.",
  "reprodutor": "Reexecutar testes e compilação em ambiente limpo, registrar logs e limitações.",
  "auditor": "Encaminhar candidato completo ao auditor terminal existente; não emitir FINAL_ROOT por conta própria.",
  "arquivista": "Preservar rotas refutadas, supersedidas e fontes versionadas."
};
const focus={
  "RH": "Construir coeficientes explícitos com residualSq→0; usar integrable_residual, DN_antitone e rh_iff_DN; testar cauda sem assumir RH.",
  "Beal": "Excluir casos primitivos residuais; B2/B8, coprimalidade, congruências e valorações; separar casos finitos de universalidade.",
  "NS": "Estimar enstrofia genuína até horizonte finito com absorção e escala corretas; tratar continuação independentemente.",
  "PNP": "Construir separação NP\\P com limite inferior universal sobre máquinas; distinguir circuitos restritos.",
  "Hodge": "Construir ciclos algébricos geradores das classes racionais genuínas; explicitar mapa de ciclos e ligação L3.",
  "BSD": "Atacar desigualdades de posto e fórmula refinada separadamente; curvas genuínas, O6/O7 e L4.",
  "YM": "Construir limite contínuo 4D não trivial, correspondência genuína e gap positivo; rejeitar modelos gaussianos ou apenas finitos."
};
function makePlan(lines,record,source,req,work,focus){
 const r=new Map(record.map(x=>[x.id,x]));
 const lanes=lines.map(l=>{
  const v=r.get(l.id)?.vetor_proved;
  if(!v||Object.keys(v).length!==Object.keys(req).length||Object.keys(req).some(k=>![0,1,2].includes(v[k])))throw Error("invalid vector "+l.id);
  const target={line:l.id,statement:l.statement_root,producer:l.producer,gate:l.gate_file,theorem:l.gate_theorem,bridges:l.bridges,obligations:l.obligations,link:l.linking,source};
  const jobs=[...Object.keys(work),...Object.keys(req).map(x=>"juiz."+x)].map(role=>({id:l.id+":"+role,role,status:"queued"}));
  return {target,focus:focus[l.id],gap:Object.values(v).reduce((a,b)=>a+2-b,0),pending:Object.keys(v).filter(k=>v[k]!==2),jobs};
 });
 return {source,scope:"queue from stored audit; not fresh certification",lanes,job_count:lanes.reduce((a,l)=>a+l.jobs.length,0),certificate_issued:false};
}
function validatePacket(p,t,req){
 if(!p||typeof p!=="object")return {ready:false,issues:["missing packet"],certificate_issued:false};
 const issues=[], hex=x=>typeof x==="string"&&/^[0-9a-f]{64}$/.test(x);
 for(const k of ["line","statement","source","theorem"])if(p.target?.[k]!==t[k])issues.push("target mismatch "+k);
 for(const k of ["artifact_sha256","target_sha256","dependency_sha256","log_sha256"])if(!hex(p[k]))issues.push("invalid "+k);
 if(p.conditional!==false||!["positive","negative"].includes(p.result))issues.push("missing unconditional endpoint candidate");
 const reviews=Array.isArray(p.reviews)?p.reviews:[];
 for(const role of ["revisor_a","revisor_b","reprodutor",...Object.keys(req).map(k=>"juiz."+k)]){
  const a=reviews.filter(x=>x?.role===role);
  if(a.length!==1||a[0].verdict!=="pass"||!a[0].reviewer||!hex(a[0].evidence_sha256)||["artifact_sha256","target_sha256","dependency_sha256"].some(k=>a[0][k]!==p[k]))issues.push("missing unique artifact-bound pass "+role);
 }
 const names=reviews.filter(x=>["revisor_a","revisor_b"].includes(x?.role)).map(x=>x.reviewer);
 if(!p.author||new Set(names).size!==2||names.includes(p.author))issues.push("independence not recorded");
 return {ready:issues.length===0,issues,certificate_issued:false,scope:"structural only; hashes, reviewer identity and mathematical evidence not authenticated"};
}
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
const source=(()=>{try{return execFileSync('git',['rev-parse','HEAD'],{cwd:fileURLToPath(new URL('../',import.meta.url)),encoding:'utf8',stdio:['ignore','pipe','ignore']}).trim();}catch{return process.env.SHANTI_SOURCE_SHA||process.env.RAILWAY_GIT_COMMIT_SHA||'unknown';}})();
const p=makePlan(read('../scripts/terminal_gates.json').lines,read('./registro_calculado.json').linhas,source,requirements,workflow,focus);
const [cmd,arg]=process.argv.slice(2);
const output=x=>console.log(JSON.stringify(x,null,2));
if(cmd==='plan')output(p);
else if(cmd==='job'){const l=p.lanes.find(x=>x.jobs.some(j=>j.id===arg));if(!l)throw Error('unknown job');const j=l.jobs.find(j=>j.id===arg);output({...j,target:l.target,focus:l.focus,contract:j.role.startsWith('juiz.')?requirements[j.role.slice(5)]:workflow[j.role],output:'Exact claim, mathematical derivation or check, scope, assumptions, dependencies, artifact, evidence, verification actually performed, first unresolved step. Do not edit terminal flags.'});}
else if(cmd==='packet'){const x=JSON.parse(readFileSync(arg,'utf8'));const l=p.lanes.find(y=>y.target.line===x.target?.line);if(!l)throw Error('unknown line');output(validatePacket(x,l.target,requirements));}
else throw Error('plan | job LINE:ROLE | packet FILE');

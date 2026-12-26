import json,sys,hashlib,subprocess,os
R1,R2,BLOQ,OUT=sys.argv[1:5]
bloq=json.load(open(BLOQ)); itens=bloq['itens']
porNome={}
for x in itens:
    if x['tipo'] in ('ELO_FINAL_ROOT_ABERTO',): porNome.setdefault(x['nome_lean'],[]).append(x)
    elif x['tipo']=='HIPOTESE_NOMEADA': porNome.setdefault(x['id'],[]).append(x)
    elif x['tipo']=='OBRIGACAO_REGISTRO':
        k={'B3':'ATK.MotorAlvos.B3','B4':'ATK.MotorAlvos.B4','O1m':'ATK.MotorAlvos.O1m','B2':'FermatLastTheorem'}.get(x['id'],x['falta'])
        porNome.setdefault(k,[]).append(x)
def conv(t, lote):
    n=t['nome_lean']; bs=porNome.get(n,[])
    base={'nome_lean':n,'lote':lote,'bloqueios':[{'tipo':b['tipo'],'id':b['id'],'problema':b['problema'],'estado_registro':b['estado']} for b in bs]}
    if 'erro' in t:
        base.update({'resultado':'NAO_PROCESSADO','motivo':t['erro'][:300]}); return base
    folhas=[]
    for f in t['folhas']:
        fe=f['fechamento']; sd=f.get('subdivisao') or None
        rf=sd.get('residuo_fechado') if isinstance(sd,dict) else None
        if fe or rf:
            lado=(fe or rf)['lado']
            est='VERIFICATION_REQUIRED'; nota=('refutação' if lado=='refutacao' else 'prova')+' aceita pelo kernel na Mathlib d13f23b (Lean 4.34.1); CLOSED_MATH depois de reconferir no pino 56a0058'
        else:
            ident = t['melhor_reescrita']=='identidade' and len(t['folhas'])==1 and bs
            est = bs[0]['estado'] if ident else f['estado_local']
            nota='folha aberta'
        folhas.append({'enunciado_lean':f['enunciado_lean'],'texto_reelabora':f['texto_reelabora'],'estado':est,'nota':nota,
            'fechamento':fe,'subdivisao':sd,'tamanho_desdobrado':f['tamanho']})
    ab=[x for x in folhas if x['nota']=='folha aberta']
    fech_motor = len(ab)==0 and t['certificado_reducao'].get('aceito',False)
    bt=t['base_alvo_inteiro']; fech_base=bool(bt['prova'] or bt['refutacao'])
    base.update({'tipo_do_alvo':t['tipo_do_alvo'],'alvo_exato':t['alvo_exato'],
        'reescritas_avaliadas':len(t['reescritas_avaliadas']),'melhor_reescrita':t['melhor_reescrita'],'classe_da_reducao':t['classe_da_reducao'],
        'certificado_reducao':t['certificado_reducao'],'folhas':folhas,'folhas_fechadas':len(folhas)-len(ab),'folhas_abertas':len(ab),
        'folha_minima_lean':[x['enunciado_lean'] for x in ab],
        'fechado_pelo_motor':fech_motor,'fechado_pela_busca_comum':fech_base,'busca_comum':bt,
        'reescritas_top':[{k:r.get(k) for k in ('reescrita','classe','folhas','abertas_triagem','tamanho_aberto')} for r in t['reescritas_avaliadas'][:8]],
        'ms':t['ms']})
    return base
r1=json.load(open(R1)); r2=json.load(open(R2))
alvos=[conv(t,1) for t in r1]+[conv(t,2) for t in r2]
# dedup by nome (lote 2 repete SATNotInP e EnstrophyAPrioriBound): manter lote 1
vis=set(); uniq=[]
for a in alvos:
    if a['nome_lean'] in vis: continue
    vis.add(a['nome_lean']); uniq.append(a)
proc=[a for a in uniq if a.get('resultado')!='NAO_PROCESSADO']
m={'alvos_distintos':len(uniq),'processados':len(proc),
   'fechados_motor':sum(a['fechado_pelo_motor'] for a in proc),'fechados_busca_comum':sum(a['fechado_pela_busca_comum'] for a in proc),
   'folhas_total':sum(len(a['folhas']) for a in proc),'folhas_fechadas_motor':sum(a['folhas_fechadas'] for a in proc),
   'so_motor':[a['nome_lean'] for a in proc if a['fechado_pelo_motor'] and not a['fechado_pela_busca_comum']],
   'so_busca_comum':[a['nome_lean'] for a in proc if a['fechado_pela_busca_comum'] and not a['fechado_pelo_motor']],
   'ambos':[a['nome_lean'] for a in proc if a['fechado_pela_busca_comum'] and a['fechado_pelo_motor']],
   'certificados_de_reducao_aceitos':sum(1 for a in proc if a['certificado_reducao'].get('aceito'))}
json.dump({'alvos':uniq,'medida':m},open(OUT,'w'),ensure_ascii=False,indent=1)
print(json.dumps(m,ensure_ascii=False,indent=1))

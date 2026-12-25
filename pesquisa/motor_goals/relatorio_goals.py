import json,sys,hashlib,subprocess
res=json.load(open(sys.argv[1])); bloq=json.load(open(sys.argv[2])); out=sys.argv[3]
itens={x['nome_lean']:x for x in bloq['itens'] if x['tipo']=='ELO_FINAL_ROOT_ABERTO'}
controles={'ATK.Conditional.Riemann.BaezDuarteCriterion':'B1','ATK.BohrLandau.TeoremaBohrLandau':'B9'}
def sha(p): return hashlib.sha256(open(p,'rb').read()).hexdigest()
alvos=[];mf=mb=tot=0;fech_ctrl=[]
for t in res:
    n=t['nome_lean']; it=itens.get(n); ctrl=controles.get(n)
    if 'erro' in t:
        alvos.append({'nome_lean':n,'erro':t['erro']}); continue
    folhas=[]
    for f in t['folhas']:
        fe=f['fechamento']; sd=f.get('subdivisao')
        rf=(sd or {}).get('residuo_fechado') if sd else None
        if fe or rf:
            est='VERIFICATION_REQUIRED'; nota='aceito pelo kernel na Mathlib d13f23b; reconferir no pino 56a0058 antes de CLOSED_MATH'
            if (fe or rf).get('lado')=='refutacao': nota='refutação '+nota
        else:
            est = it['estado'] if (it and t['melhor_reescrita']=='identidade' and len(t['folhas'])==1) else f['estado_local']
            nota='folha aberta'
        folhas.append({'enunciado_lean':f['enunciado_lean'],'reelabora_do_texto':f['texto_reelabora'],'estado':est,'nota':nota,
                       'fechamento_kernel':fe,'subdivisao':sd,'tamanho_desdobrado':f['tamanho']})
    abertas=[x for x in folhas if x['nota']=='folha aberta']
    fechadas=len(folhas)-len(abertas)
    base=t['base_alvo_inteiro']; bok=bool(base['prova'] or base['refutacao'])
    reg={'id':(it or {}).get('id', ctrl and ('controle '+ctrl)),'problema':(it or {}).get('problema','RH' if ctrl else None),
         'estado_registro':(it or {}).get('estado','VERIFICATION_REQUIRED' if ctrl else None),'falta_registro':(it or {}).get('falta'),
         'nome_lean':n,'tipo_do_alvo':t['tipo_do_alvo'],'alvo_exato':t['alvo_exato'],
         'reescritas_avaliadas':len(t['reescritas_avaliadas']),'melhor_reescrita':t['melhor_reescrita'],
         'classe_da_reducao':t['classe_da_reducao'],'certificado_reducao':t['certificado_reducao'],
         'folhas':folhas,'folhas_fechadas':fechadas,'folhas_abertas':len(abertas),
         'folha_minima':[x['enunciado_lean'] for x in abertas],
         'alvo_fechado_pelo_motor': len(abertas)==0 and t['certificado_reducao'].get('aceito',False),
         'busca_comum_no_alvo_inteiro':base,'ms':t['ms'],
         'reescritas_resumo':t['reescritas_avaliadas'][:12]}
    alvos.append(reg)
    if not ctrl:
        tot+=1; mf+=1 if reg['alvo_fechado_pelo_motor'] else 0; mb+=1 if bok else 0
json.dump({'alvos':alvos,'medida':{'alvos_elos_abertos':tot,'fechados_pelo_motor':mf,'fechados_pela_busca_comum':mb}},open(out,'w'),ensure_ascii=False,indent=1)
print(tot,mf,mb)
for a in alvos:
    if 'erro' in a: print('ERRO',a['nome_lean']); continue
    print(a['id'],a['nome_lean'],a['melhor_reescrita'],a['classe_da_reducao'],'F',a['folhas_fechadas'],'A',a['folhas_abertas'],[x['estado'] for x in a['folhas']])

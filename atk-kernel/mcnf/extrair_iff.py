import re,glob,json,sys
out=[]
for f in glob.glob('atk-kernel/ATK/**/*.lean',recursive=True):
    s=open(f,encoding='utf-8',errors='ignore').read()
    ns=re.findall(r'^namespace (\S+)',s,re.M)
    for m in re.finditer(r'^(?:theorem|lemma) ([^\s(:{\[]+)(.*?):=',s,re.M|re.S):
        sig=' '.join(m.group(2).split())
        if '↔' not in sig: continue
        # conclusion = after the last top-level ' : '
        depth=0;cut=None
        for i,ch in enumerate(sig):
            if ch in '([{⟨':depth+=1
            elif ch in ')]}⟩':depth-=1
            elif ch==':' and depth==0 and sig[i-1:i+2]==' : ':cut=i
        if cut is None: continue
        hyp,concl=sig[:cut],sig[cut+1:].strip()
        if concl.count('↔')!=1: continue
        a,b=[x.strip() for x in concl.split('↔')]
        out.append({"arq":f[len('atk-kernel/'):],"ns":ns[-1] if ns else "","nome":m.group(1),"hip":hyp.strip(),"a":a,"b":b})
json.dump(out,open(sys.argv[1],'w'),ensure_ascii=False,indent=0)
print(len(out))

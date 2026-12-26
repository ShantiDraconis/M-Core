import re,os,sys,json,subprocess
decl=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|instance|def|abbrev)\s+([^\s:({\[]+)',re.M)
def idx_repo(root,prefix,files):
    out=[]
    for rel in files:
        p=os.path.join(root,rel)
        try: s=open(p,encoding='utf-8',errors='replace').read()
        except: continue
        ns=[]
        ms=list(decl.finditer(s))
        for i,m in enumerate(ms):
            end=ms[i+1].start() if i+1<len(ms) else len(s)
            chunk=s[m.end():end]
            j=chunk.find(':=')
            jw=chunk.find(' where')
            if j<0: continue
            head=chunk[:j]
            body=chunk[j:]
            if head.lstrip().startswith(':'):
                typ=' '.join(head.lstrip()[1:].split())
                args=False
            else:
                # split binders / type at last top-level ':'
                depth=0;pos=-1
                for k,ch in enumerate(head):
                    if ch in '([{⦃': depth+=1
                    elif ch in ')]}⦄': depth-=1
                    elif ch==':' and depth==0: pos=k
                if pos<0: continue
                typ=' '.join(head[pos+1:].split()); args=True
            out.append({'repo':prefix,'file':rel,'kind':m.group(1),'name':m.group(2),'type':typ,'args':args,
                        'sorry':bool(re.search(r'\bsorry\b|\badmit\b',body[:4000]))})
    return out
if __name__=='__main__':
    root,prefix=sys.argv[1],sys.argv[2]
    files=subprocess.run(['git','-C',root,'ls-files','*.lean'],capture_output=True,text=True).stdout.split()
    r=idx_repo(root,prefix,files)
    json.dump(r,open(f'/home/claude/mapa/idx_{prefix}.json','w'),ensure_ascii=False)
    print(prefix,len(files),'arquivos',len(r),'declarações')

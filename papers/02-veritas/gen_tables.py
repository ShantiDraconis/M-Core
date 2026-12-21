# Generates the operation tables of veritas.tex from the definitions (doubled scale 0,1,2).
G={'0':0,'h':1,'1':2}
names={(2,0):'V',(0,2):'F',(2,2):'C',(0,0):'N',(1,1):'I',(2,1):'(1,\\tfrac12)',(1,0):'(\\tfrac12,0)',(0,1):'(0,\\tfrac12)',(1,2):'(\\tfrac12,1)'}
vals=[(2,0),(0,2),(2,2),(0,0),(1,1)]
neg=lambda x:(x[1],x[0])
e=lambda x,y:(min(x[0],y[0]),max(x[1],y[1]))
ou=lambda x,y:(max(x[0],y[0]),min(x[1],y[1]))
cons=lambda x,y:(min(x[0],y[0]),min(x[1],y[1]))
acc=lambda x,y:(max(x[0],y[0]),max(x[1],y[1]))
def nm(v): return '$'+names[v]+'$'
def tab(op,sym):
  s="\\begin{tabular}{c|ccccc}\n$"+sym+"$ & "+" & ".join(nm(v) for v in vals)+"\\\\\\hline\n"
  for x in vals: s+=nm(x)+" & "+" & ".join(nm(op(x,y)) for y in vals)+"\\\\\n"
  return s+"\\end{tabular}"
for op,sym,f in [(e,'\\wedge','and'),(ou,'\\vee','or'),(cons,'\\otimes','cons'),(acc,'\\oplus','acc')]:
  open('./%s.tex'%f,'w').write(tab(op,sym))

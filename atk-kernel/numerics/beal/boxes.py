import math, sys, json
B=int(sys.argv[1])
pw={}
for c in range(1,B+1):
  for z in range(3,B+1):
    pw.setdefault(c**z,[]).append((c,z))
bad=[];sol=0
for a in range(1,B+1):
  for x in range(3,B+1):
    ax=a**x
    for b in range(1,B+1):
      for y in range(3,B+1):
        s=ax+b**y
        for (c,z) in pw.get(s,[]):
          sol+=1
          if math.gcd(math.gcd(a,b),c)==1: bad.append((a,b,c,x,y,z))
print(json.dumps({"B":B,"solucoes":sol,"contraexemplos":bad}))

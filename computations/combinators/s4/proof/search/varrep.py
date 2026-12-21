from nf import *
import sys
T=sys.argv[2] if len(sys.argv)>2 else 'XXX(XXX)XXXXXXXX'
idx=[i for i,c in enumerate(T) if c=='X']
B=int(sys.argv[1])
def run(s):
    ev=Ev(B)
    try:
        u=nf_of(parse(s),ev); return 'NF %d'%leaves(u)
    except Budget as e: return 'DIV? %s depth %d'%(e,ev.maxdepth)
print(T,run(T))
for i in idx:
    s=T[:i]+'a'+T[i+1:]
    print(s,run(s),flush=True)

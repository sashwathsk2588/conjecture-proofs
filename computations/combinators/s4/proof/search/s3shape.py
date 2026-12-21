from stack import *
import sys
NB=int(sys.argv[1]); NQ=int(sys.argv[2]); BUD=int(sys.argv[3])
NF=nf_enum(max(NB,NQ))
Bs=[u for n in range(1,NB+1) for u in NF[n] if len(NODES[u][1])==3]
Qs=[u for n in range(1,NQ+1) for u in NF[n] if len(NODES[u][1])<=3]
s_,t_=var('s'),var('t')
print(len(Bs),len(Qs),flush=True)
hits=0
for B in Bs:
    for Q in Qs:
        ev=Ev(10**5)
        ys=[B]
        try:
            for m in range(8): ys.append(ev.apply(Q,ys[-1]))
            Fs=[ev.apply(B,y) for y in ys]
        except Budget: continue
        if len(set(Fs))<len(Fs): continue
        Fset={F:m for m,F in enumerate(Fs)}
        for nargs in (1,2):
            s=SEv(BUD)
            try:
                s.app(Fs[1],*[s_,t_][:nargs]); continue
            except Budget: pass
            ms=[Fset[f] for f,v in s.stack if f in Fset]
            if any(m>=2 for m in ms):
                hits+=1
                print('HIT B=',shows(B),' Q=',shows(Q),' nargs',nargs,' ms',ms[:10],flush=True)
                break
print('hits',hits)

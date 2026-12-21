exec(open('gen4.py').read().split("unit='2562")[0])
exec(open('segrel.py').read().split('for seg in [4,5]')[0])
unit='2562562356125655615561'
res={}
for seg in [3,4,5]:
    lo,hi=idx[seg],idx[seg+1]; sp=path[lo:hi]
    p=lo+sp.rfind(unit)+22          # end-of-loop frame
    q=idx[seg+1]+50+22               # through B, marker, A and one unit of next segment
    f,v=st[p]; ref=path[p:q]
    gg=canon(generalize(f,v,ref)); res[seg]=gg
    print('seg',seg,'horizon',len(ref),'generalised dag',len(subterms(gg)),flush=True)
print('same skeleton across segments:',len(set(res.values()))==1)
gg=res[4]; Fv,Vv=NODES[gg][1]
L=len(path[idx[5]-0:idx[5]+50])+ (idx[5]-(idx[4]+path[idx[4]:idx[5]].rfind(unit)+22))
s=SBEv(20000)
try: s.apply(Fv,Vv)
except Budget: pass
print('schematic path ok:', ''.join(map(str,s.path))[:72]==path[idx[4]+path[idx[4]:idx[5]].rfind(unit)+22:][:72])
fr=s.st[L]; e={}
print('frame after transition is unit-skeleton instance:', match(g,mk('@',fr),e))
if e:
    pe=peel(e['v1']); print('v1 = W(...)?', pe is not None)
    if pe:
        h=pe['HOLE']; print('HOLE is a variable of T:', not NODES[h][1] and NODES[h][0].startswith('v'), shows(h,None,60))

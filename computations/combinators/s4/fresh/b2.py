exec(open('bchain.py').read())
def frame_at(pos):
    e={}; ok=match(G,mk('@',st[pos]),e); return ok,e
def locate(x,regs,maxd=6):
    """find x as register value or subterm of a register (path), BFS limited depth"""
    for k,v in regs.items():
        if v==x: return (k,())
    for k,v in regs.items():
        frontier=[(v,())]
        for d in range(maxd):
            nf=[]
            for (t,p) in frontier:
                for i,ch in enumerate(NODES[t][1]):
                    if ch==x: return (k,p+(i,))
                    nf.append((ch,p+(i,)))
            frontier=nf
            if len(frontier)>20000: break
    return None
for k in range(3,7):
    lo=idx[k]
    okE,E=frame_at(lo+50+22*k)
    okF,Fn=frame_at(idx[k+1]+50)
    print('seg',k,'end-frame matches',okE,'depth of v1',depth(E['v1'])[0] if okE else '-', 'next first frame matches',okF)
    if not (okE and okF): continue
    # registers of next frame
    for r in sorted(Fn,key=lambda s:int(s[1:]) if s[1:].isdigit() else -1):
        if r=='v1':
            pe=peel(Fn['v1'])
            print('  v1 = W(HOLE=',locate(pe['HOLE'],E),')')
            for q in sorted(pe):
                if q!='HOLE': print('     W.%s <-'%q, locate(pe[q],E), 'dag',len(subterms(pe[q])))
        else:
            print('  %s <-'%r, locate(Fn[r],E), 'dag',len(subterms(Fn[r])))

exec(open('bchain.py').read())
from collections import deque
def frame_at(pos):
    e={}; ok=match(G,mk('@',st[pos]),e); return ok,e
def locate(x,regs):
    best=None
    for k,v in regs.items():
        if not k.startswith('v') or not k[1:].isdigit(): continue
        seen={v:()}; dq=deque([v])
        while dq:
            t=dq.popleft()
            if t==x:
                p=seen[t]
                if best is None or len(p)<len(best[1]): best=(k,p)
                break
            for i,ch in enumerate(NODES[t][1]):
                if ch not in seen: seen[ch]=seen[t]+(i,); dq.append(ch)
    return best
for k in range(3,7):
    lo=idx[k]
    okE,E=frame_at(lo+50+22*k)
    okF,Fn=frame_at(idx[k+1]+50)
    okS,S=frame_at(lo+50)
    print('seg',k, okE,okF,okS)
    pe=peel(Fn['v1'])
    print('  new nest HOLE == seg-k first nest?', pe['HOLE']==S['v1'], ' located in end frame at', locate(pe['HOLE'],E))
    for q in sorted(pe,key=lambda s:(len(s),s)):
        if q!='HOLE': print('     W.%s <-'%q, locate(pe[q],E))
    for r in sorted(Fn,key=lambda s:int(s[1:]) if s[1:].isdigit() else -1):
        if r!='v1': print('  %s <-'%r, locate(Fn[r],E))

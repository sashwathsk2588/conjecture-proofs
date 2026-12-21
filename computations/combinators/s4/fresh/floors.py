from hc import *
import sys
t=parse(sys.argv[1]); S=int(sys.argv[2])
traj=[]
for i in range(S):
    traj.append(t); t=hstep(t)
L=[len(NODES[u][1]) for u in traj]
m=[0]*S; cur=10**9
for i in range(S-1,-1,-1):
    cur=min(cur,L[i]); m[i]=cur
fl=[i for i in range(S-2000) if L[i]==m[i]]
print('floor times',len(fl),fl[:80])
names={}
def nm(a):
    if a not in names: names[a]='e%d'%len(names)
    return names[a]
for i in fl[:60]:
    a=NODES[traj[i]][1]
    print(i,L[i],' '.join(nm(x) for x in a[:5]), [size(x) for x in a[:5]])

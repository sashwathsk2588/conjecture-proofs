import sys, itertools
from backsearch import *
# all terms up to size k
def terms(n):
    if n==1: return [X]
    r=[]
    for i in range(1,n):
        for f in terms(i):
            for a in terms(n-i): r.append((f,a))
    return r
pool = ['a'] + terms(1)+terms(2)+terms(3)
pool = ['a','b','c', X, (X,X), ((X,X),X), (X,(X,X))]
starts=set()
for a in pool:
  for b in pool:
    for c in pool:
      if size(a)+size(b)+size(c) <= int(sys.argv[2]):
        starts.add(ap(U,a,b,c))
best,out = search(list(starts), int(sys.argv[1]), 0)
print('starts',len(starts),'explored',len(out))
by={}
for s,t in out: by.setdefault(s,[]).append(t)
for s in sorted(by)[:6]:
    print(s, len(by[s]))
    for t in by[s][:6]: print('   ',show(t))

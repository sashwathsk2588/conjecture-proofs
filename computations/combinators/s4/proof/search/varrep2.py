from nf import *
import sys, itertools
T='XXX(XXX)XXXXXXXX'
idx=[i for i,c in enumerate(T) if c=='X']
B=int(sys.argv[1])
def run(s):
    ev=Ev(B)
    try: nf_of(parse(s),ev); return False
    except Budget as e: return True
for k in [2,3]:
  for sub in itertools.combinations(range(len(idx)),k):
    s=list(T)
    for j,i in enumerate(sub): s[idx[i]]='abc'[j]
    s=''.join(s)
    if run(s): print(s,flush=True)

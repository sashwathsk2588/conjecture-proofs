"""Check head reduction for a head loop: spine_i is a prefix of spine_j (i<j) => t_i ->+ t_i Delta."""
from hc import *
import sys
def check(t,steps):
    seen={}  # spine tuple -> step
    for j in range(steps):
        a=NODES[t][1]
        for L in range(5,len(a)+1):
            i=seen.get(a[:L])
            if i is not None: return (i,j,L)
        seen[a]=j
        t=hstep(t)
        if t is None: return 'hnf'
    return None
if __name__=='__main__':
    for s in sys.argv[2:]:
        print(s, check(parse(s),int(sys.argv[1])))

# For every normal form u with 4 arguments and at most 13 leaves, run apply(u, u) under a budget of
# 20000 firing calls and report those that do not finish. A budget overrun is only a flag, not a proof;
# the one reported (b) is proved non-terminating in PROOF.md.
import sys, threading; sys.setrecursionlimit(1000000); threading.stack_size(512*1024*1024)
import s3lib as L
def main():
    for n in range(1, 14):
        found = []; tot = 0
        for u in L.nfs(n):
            if len(u) < 4: continue
            tot += 1; L._steps[0] = 0; L.BUDGET[0] = 20000
            try: L.apply(u, u)
            except (L.Budget, RecursionError): found.append(L.show(u))
        print(f"size {n:2d}: {tot:6d} normal forms with 4 args, u u not finishing: {len(found)} {found}", flush=True)
threading.Thread(target=main).start()

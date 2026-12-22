#!/usr/bin/env python3
"""Search aid: trace the greedy descent of T14 (see explore14.py) for many frames and log,
per frame: index, digit taken, DAG size, and the node ids of c1, c2, c3, c4, b.
Writes a pickle of the digit string so later scripts can replay it exactly.

usage: python3 trace14.py MAXFRAMES BUDGET OUTPREFIX
"""
import os, sys, time, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'audit'))
sys.path.insert(0, HERE)
import engine as E
from engine import ap, nf
from explore14 import greedy_digit, X, P


def main():
    maxf = int(sys.argv[1]); budget = int(sys.argv[2]); out = sys.argv[3]
    pre = ap(X, X, X, P, X, X, X, X, X, X, X)
    m13, _ = nf(pre)
    t = ap(m13, X)
    digits = []
    T0 = time.time()
    with open(out + '.tsv', 'w') as fo:
        for i in range(maxf):
            regs = E.frame_parts(t)
            d = greedy_digit(t, budget)
            fo.write('%d\t%d\t%d\t%s\n' % (i, d, len(E.subterms(t)), ' '.join(map(str, regs))))
            if d == 0:
                break
            digits.append(d)
            t, _ = E.next_digit(t, d)
            if i % 500 == 0:
                fo.flush()
                print(i, time.time() - T0, flush=True)
    with open(out + '.digits', 'w') as fo:
        fo.write(''.join(map(str, digits)))


if __name__ == '__main__':
    main()

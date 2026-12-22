#!/usr/bin/env python3
"""Search aid: replay a digit file from T14's 13-leaf-prefix frame and test every frame
against (a) a U-subterm, (b) the base-path frames of U a b c, (c) Sigma -- with a, b, c
as pattern variables throughout.

usage: python3 match14.py DIGITFILE [STRIDE]
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'audit'))
sys.path.insert(0, HERE)
import json
import engine as E
from engine import ap, leaf, nf, match, spine, FF, NAME
from explore14 import X, P, U, SD, has_U


def main():
    digits = open(sys.argv[1]).read().strip()
    stride = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    a_, b_, c_ = leaf('a'), leaf('b'), leaf('c')
    ABC = {a_, b_, c_}
    m, _ = nf(ap(U, a_, b_))
    f = ap(m, c_)
    basef = [f]
    for ch in SD['base']:
        f, _ = E.next_digit(f, int(ch)); basef.append(f)
    ids = []
    for hd, ch in SD['sigma_nodes']:
        ids.append(ap(leaf(hd), *[ids[c] for c in ch]))
    Sig = ids[SD['sigma_root']]
    ZV = {leaf(hd) for hd, ch in SD['sigma_nodes'] if hd.startswith('z')}
    isv = lambda p: p in ZV or p in ABC
    isabc = lambda p: p in ABC
    # index base frames by spine length of c1 (cheap prefilter is just trying all)
    pre = ap(X, X, X, P, X, X, X, X, X, X, X)
    m13, _ = nf(pre)
    t = ap(m13, X)
    for i in range(len(digits) + 1):
        if i % stride == 0:
            hit = []
            if has_U(t) is not None:
                hit.append('U')
            for j, bf in enumerate(basef):
                if match(bf, t, isabc) is not None:
                    hit.append('base[%d]' % j); break
            if match(Sig, t, isv) is not None:
                hit.append('Sigma')
            if hit:
                print('HIT frame', i, hit, flush=True)
                return
        if i % 500 == 0:
            print('frame', i, flush=True)
        if i < len(digits):
            t, _ = E.next_digit(t, int(digits[i]))
    print('no hit in', len(digits) + 1, 'frames')


if __name__ == '__main__':
    main()

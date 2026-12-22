#!/usr/bin/env python3
"""Search aid: replay a digit file of T14's descent and test EVERY distinct DAG node that
occurs in any visited frame (not only whole frames) against the known non-terminating
patterns of the U family, with a, b, c as pattern variables:
  * U a b c itself (spine X X P N V a b c ...),
  * the 1309 frames f_0..f_1308 of the base path of U a b c (Lemma B),
  * Sigma (pattern variables z1..z24, a, b, c),
  * the frames of segment 6 (E6 -> E7) of U a b c.
Each distinct node is tested once (nodes are hash-consed, so the set is cumulative).

usage: python3 subscan14.py DIGITFILE [STRIDE]
"""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'audit'))
sys.path.insert(0, HERE)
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
    pats = [('base', 0, f)]
    for j, ch in enumerate(SD['base']):
        f, _ = E.next_digit(f, int(ch)); pats.append(('base', j + 1, f))
    for j, ch in enumerate(SD['segments']['6']):
        f, _ = E.next_digit(f, int(ch)); pats.append(('seg6', j + 1, f))
    ids = []
    for hd, ch in SD['sigma_nodes']:
        ids.append(ap(leaf(hd), *[ids[c] for c in ch]))
    Sig = ids[SD['sigma_root']]
    ZV = {leaf(hd) for hd, ch in SD['sigma_nodes'] if hd.startswith('z')}
    isv = lambda p: p in ZV or p in ABC
    nmax = E.leaves_count  # unused
    # prefilter: the pattern's c1 head-spine length
    def key(t):
        h, a = spine(t)
        if not (FF[h] < 0 and NAME[h] == 'X' and len(a) == 5):
            return None
        return len(spine(a[0])[1])
    byk = {}
    for nmz, j, p in pats:
        byk.setdefault(key(p), []).append((nmz, j, p))
    sigk = key(Sig)
    pre = ap(X, X, X, P, X, X, X, X, X, X, X)
    m13, _ = nf(pre)
    t = ap(m13, X)
    tested = set(); T0 = time.time(); ntest = 0
    for i in range(len(digits) + 1):
        if i % stride == 0:
            for x in E.subterms(t):
                if x in tested:
                    continue
                tested.add(x)
                k = key(x)
                if k is None:
                    continue
                ntest += 1
                h, a = spine(x)
                if len(a) == 5 and a[:2] == [] :
                    pass
                for nmz, j, p in byk.get(k, []):
                    if match(p, x, lambda q: q in ABC) is not None:
                        print('HIT frame', i, nmz, j, flush=True); return
                if k == sigk and match(Sig, x, isv) is not None:
                    print('HIT frame', i, 'Sigma', flush=True); return
            if has_U(t) is not None:
                print('HIT frame', i, 'U', flush=True); return
        if i % 2000 == 0:
            print('frame', i, 'distinct nodes tested', len(tested), 'frame-shaped', ntest,
                  '%.0fs' % (time.time() - T0), flush=True)
        if i < len(digits):
            t, _ = E.next_digit(t, int(digits[i]))
    print('no hit in', len(digits) + 1, 'frames; distinct nodes', len(tested), 'frame-shaped', ntest)


if __name__ == '__main__':
    main()

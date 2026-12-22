#!/usr/bin/env python3
"""Generate the certificate cert16.json for the 16-leaf witness (search aid; the CHECK is
check_cert.py, which shares no code with this file or with backsearch.py).

The reverse chain comes from backsearch.py (Dijkstra over reverse steps from U a b c).  Each
forward step is then located by enumerating redex positions; the certificate stores the
position (string over f/a, f = function child, a = argument child, from the root), and the
full resulting term.
"""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from backsearch import *
from fwdback import fwd, spine_of


def flat(t):
    return show(t)


def positions(t, path=''):
    """yield (path, result-of-step-at-path)"""
    if isinstance(t, str):
        return
    h, args = spine_of(t)
    if h == X and len(args) >= 5:
        x, y, z, w, v = args[:5]
        r = ap(z, ap(x, w, v), ap(y, w, v))
        # args beyond 5: the redex is the subterm at this node's 5-arg prefix; the node itself
        # is t only if len(args)==5; handled by descending along f for longer spines
        if len(args) == 5:
            yield path, r
    yield from positions(t[0], path + 'f')
    yield from positions(t[1], path + 'a')


def put(t, path, new):
    if not path:
        return new
    if path[0] == 'f':
        return (put(t[0], path[1:], new), t[1])
    return (t[0], put(t[1], path[1:], new))


def subst_var(t, env):
    if isinstance(t, str):
        return env.get(t, t)
    return (subst_var(t[0], env), subst_var(t[1], env))


def main():
    t0 = ap(X, X, X, ap(X, ap(X, X), X, ap(X, X), X), X, X, X, 'a', 'b', 'c')
    best, out = search([ap(U, 'a', 'b', 'c')], 30, 0)
    ch = None
    for k in best:
        if k[0] == t0:
            ch = chain(best, k[0], 0)
    env = {'a': X, 'b': X, 'c': X}
    ch = [subst_var(t, env) for t in ch]
    steps = []
    for cur, nxt in zip(ch, ch[1:]):
        found = [p for p, r in positions(cur) if put(cur, p, r) == nxt]
        assert found, 'no step found'
        steps.append({'pos': found[0], 'result': flat(nxt)})
    final = ch[-1]
    cert = {
        'rule': 'X x y z w v -> z (x w v) (y w v)',
        'start': flat(ch[0]),
        'start_leaves': size(ch[0]),
        'steps': steps,
        'U_pos': '',
        'a': 'X', 'b': 'X', 'c': 'X',
        'P': 'X X X', 'N': 'X (X X X) X', 'V': 'X X X (X (X X X) X) (X (X X X) X)',
    }
    json.dump(cert, open(os.path.join(HERE, 'cert16.json'), 'w'), indent=1)
    print('steps', len(steps), 'start leaves', size(ch[0]), 'final leaves', size(final))


main()

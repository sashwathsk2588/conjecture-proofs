#!/usr/bin/env python3
"""Independent checker (plain tree rewriting, no sharing, no memo, no imports from the search code).

usage: check_cert.py CERT.json [--mutate]
Certificate: start term (flat string, left-assoc application, X leaves), a list of steps
{pos, result}; pos is a string over f/a from the root (f = function child, a = argument child).
Each step must rewrite the subterm at pos, which must be X applied to exactly 5 arguments,
by  X x y z w v -> z (x w v) (y w v), and the whole result must equal the stated result.
Finally the subterm at U_pos must be  X X P N V a b c  with the stated P, N, V, a, b, c.
--mutate runs corrupted copies (wrong position, wrong result, dropped step, wrong a) and
requires each to be rejected.
"""
import json, sys, copy


def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = [0]

    def seq():
        items = []
        while pos[0] < len(toks) and toks[pos[0]] != ')':
            if toks[pos[0]] == '(':
                pos[0] += 1
                items.append(seq())
                assert toks[pos[0]] == ')'
                pos[0] += 1
            else:
                assert toks[pos[0]] == 'X', toks[pos[0]]
                items.append('X')
                pos[0] += 1
        r = items[0]
        for a in items[1:]:
            r = (r, a)
        return r
    r = seq()
    assert pos[0] == len(toks)
    return r


def leaves(t):
    return 1 if t == 'X' else leaves(t[0]) + leaves(t[1])


def spine(t):
    args = []
    while t != 'X':
        args.append(t[1])
        t = t[0]
    return t, args[::-1]


def get(t, path):
    for ch in path:
        t = t[0] if ch == 'f' else t[1]
    return t


def put(t, path, new):
    if not path:
        return new
    if path[0] == 'f':
        return (put(t[0], path[1:], new), t[1])
    return (t[0], put(t[1], path[1:], new))


def step_at(t, path):
    node = get(t, path)
    h, args = spine(node)
    if len(args) != 5:
        raise ValueError('not a 5-argument X node at ' + path)
    x, y, z, w, v = args
    new = (((z, ((x, w), v))), ((y, w), v))
    return put(t, path, new)


def check(cert, verbose=True):
    t = parse(cert['start'])
    n0 = leaves(t)
    for i, st in enumerate(cert['steps']):
        t = step_at(t, st['pos'])
        if t != parse(st['result']):
            raise ValueError('step %d result mismatch' % i)
    sub = get(t, cert['U_pos'])
    h, args = spine(sub)
    P, N, V = parse(cert['P']), parse(cert['N']), parse(cert['V'])
    a, b, c = parse(cert['a']), parse(cert['b']), parse(cert['c'])
    want = ['X', P, N, V, a, b, c]
    if len(args) < 7 or args[:7] != want:
        raise ValueError('final subterm is not U a b c')
    # U = X X P N V must match the definitions P = X X X, N = X P X, V = X X X N N
    if P != parse('X X X') or N != ((P, 'X') and (('X', P), 'X')) or V != (((('X', 'X'), 'X'), N), N):
        raise ValueError('P N V are not the definitions')
    if verbose:
        print('OK: %d leaves, %d steps, U a b c at position "%s" with a=%s b=%s c=%s; final term %d leaves'
              % (n0, len(cert['steps']), cert['U_pos'], cert['a'], cert['b'], cert['c'], leaves(t)))
    return True


def main():
    cert = json.load(open(sys.argv[1]))
    check(cert)
    if '--mutate' in sys.argv:
        muts = []
        m = copy.deepcopy(cert); m['steps'][0]['pos'] = m['steps'][0]['pos'] + 'f'; muts.append(('wrong position', m))
        m = copy.deepcopy(cert); m['steps'][1]['result'] = m['steps'][1]['result'] + ' X'; muts.append(('wrong result', m))
        m = copy.deepcopy(cert); del m['steps'][2]; muts.append(('dropped step', m))
        m = copy.deepcopy(cert); m['a'] = 'X X'; muts.append(('wrong a', m))
        m = copy.deepcopy(cert); m['start'] = m['start'] + ' X'; muts.append(('start with extra leaf', m))
        m = copy.deepcopy(cert); m['steps'][0], m['steps'][1] = m['steps'][1], m['steps'][0]; muts.append(('swapped steps', m))
        bad = 0
        for name, m in muts:
            try:
                check(m, verbose=False)
                print('MUTATION ACCEPTED (bad):', name)
                bad += 1
            except Exception as e:
                print('mutation rejected:', name, '->', str(e)[:60])
        sys.exit(1 if bad else 0)


main()

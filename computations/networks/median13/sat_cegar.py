#!/usr/bin/env python3
"""CEGAR SAT search for a median network on n channels with m comparators.

Usage: sat_cegar.py n m [--init K] [--add K] [--seed S] [--timeout SEC] [--cadical PATH]
                    [--sym] [--out-channel C] [--tag NAME]
Encoding (all unconditional unless --sym):
  p[k][e]   comparator k is pair e=(i<j)          exactly one per k
  o[c]      output channel is c                    exactly one
  for each input x in the current set, step k, channel c: value var v[x][k][c].
  The final value on the chosen output channel must equal the majority bit.
Symmetry breaking (--sym), each valid for median networks with a free output channel:
  (S1) two ADJACENT comparators on disjoint channel pairs commute, so within
       any run of commuting neighbours we may sort by pair index: forbid
       p[k][e1] & p[k+1][e2] when e1,e2 disjoint and idx(e1) > idx(e2).
       (Bubble-sorting by this rule terminates and preserves the function.)
  (S2) the last comparator must touch the output channel (a trailing comparator
       not touching it can be deleted without changing the output channel's value).
CEGAR: solve on a subset of 0/1 inputs, test the model network on all
C(n,h-1)+C(n,h) inputs, add failing inputs, repeat.  UNSAT on a subset (+ the
symmetry assumptions above) proves no network with m comparators exists.
"""
import argparse, itertools, random, subprocess, sys, time, os

ap = argparse.ArgumentParser()
ap.add_argument('n', type=int); ap.add_argument('m', type=int)
ap.add_argument('--init', type=int, default=30)
ap.add_argument('--add', type=int, default=8)
ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--timeout', type=float, default=600)
ap.add_argument('--sym', action='store_true')
ap.add_argument('--out-channel', type=int, default=None)
ap.add_argument('--cadical', default=os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/cadical'))
ap.add_argument('--tag', default='run')
args = ap.parse_args()
n, m = args.n, args.m
h = (n + 1) // 2
random.seed(args.seed)
pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
E = len(pairs)
allin = [x for x in range(1 << n) if bin(x).count('1') in (h - 1, h)]
want = {x: 1 if bin(x).count('1') >= h else 0 for x in allin}

nv = 0
def new():
    global nv
    nv += 1
    return nv

P = [[new() for _ in range(E)] for _ in range(m)]
O = [new() for _ in range(n)]
A = [[new() for _ in range(n)] for _ in range(m)]   # c is the low channel at step k
B = [[new() for _ in range(n)] for _ in range(m)]   # c is the high channel at step k
base = []
def amo_eo(vs):
    base.append(list(vs))
    for a, b in itertools.combinations(vs, 2):
        base.append([-a, -b])
for k in range(m):
    amo_eo(P[k])
    for c in range(n):
        lo = [P[k][e] for e, (i, j) in enumerate(pairs) if i == c]
        hi = [P[k][e] for e, (i, j) in enumerate(pairs) if j == c]
        base.append([-A[k][c]] + lo)
        for l in lo: base.append([-l, A[k][c]])
        base.append([-B[k][c]] + hi)
        for l in hi: base.append([-l, B[k][c]])
amo_eo(O)
if args.out_channel is not None:
    base.append([O[args.out_channel]])
if args.sym:
    for k in range(m - 1):
        for e1, (a, b) in enumerate(pairs):
            for e2, (c, d) in enumerate(pairs):
                if e1 > e2 and len({a, b, c, d}) == 4:
                    base.append([-P[k][e1], -P[k + 1][e2]])
    for c in range(n):
        base.append([-O[c], A[m - 1][c], B[m - 1][c]])

def input_clauses(x, cl):
    """append clauses for one input; returns nothing"""
    global nv
    v = [[new() for _ in range(n)] for _ in range(m + 1)]
    for c in range(n):
        cl.append([v[0][c] if (x >> c) & 1 else -v[0][c]])
    for k in range(m):
        L, H, mn, mx = new(), new(), new(), new()
        for c in range(n):
            a, b, u = A[k][c], B[k][c], v[k][c]
            cl += [[-a, -L, u], [-a, L, -u], [-b, -H, u], [-b, H, -u]]
        cl += [[-mn, L], [-mn, H], [mn, -L, -H], [-mx, L, H], [mx, -L], [mx, -H]]
        for c in range(n):
            a, b, u, w = A[k][c], B[k][c], v[k][c], v[k + 1][c]
            cl += [[-a, -w, mn], [-a, w, -mn], [-b, -w, mx], [-b, w, -mx],
                   [a, b, -w, u], [a, b, w, -u]]
    for c in range(n):
        cl.append([-O[c], v[m][c] if want[x] else -v[m][c]])

def run(net, out, x):
    v = [(x >> c) & 1 for c in range(n)]
    for i, j in net:
        if v[i] > v[j]: v[i], v[j] = v[j], v[i]
    return v[out]

cur = random.sample(allin, min(args.init, len(allin)))
t0 = time.time()
log = open('logs/sat_%s.log' % args.tag, 'a')
def say(s):
    s = '[%6.0fs] %s' % (time.time() - t0, s)
    print(s); log.write(s + '\n'); log.flush()
say('start n=%d m=%d sym=%s out=%s init=%d add=%d seed=%d' % (n, m, args.sym, args.out_channel, args.init, args.add, args.seed))
it = 0
while True:
    it += 1
    nv_save = nv
    cl = list(base)
    for x in cur: input_clauses(x, cl)
    path = 'logs/_tmp_%s.cnf' % args.tag
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    nvars = nv
    nv = nv_save
    left = args.timeout - (time.time() - t0)
    if left <= 0:
        say('TIMEOUT'); break
    try:
        r = subprocess.run([args.cadical, '-q', '-t', str(int(left)), path], capture_output=True, text=True, timeout=left + 30)
    except subprocess.TimeoutExpired:
        say('TIMEOUT'); break
    out = r.stdout
    if 's UNSATISFIABLE' in out:
        say('iter %d |inputs|=%d vars=%d clauses=%d -> UNSAT (assumptions: %s)' % (it, len(cur), nvars, len(cl), 'sym S1,S2' if args.sym else 'none'))
        break
    if 's SATISFIABLE' not in out:
        say('iter %d UNKNOWN/timeout' % it); break
    model = set()
    for line in out.splitlines():
        if line.startswith('v'):
            for t in line.split()[1:]:
                t = int(t)
                if t > 0: model.add(t)
    net = []
    for k in range(m):
        e = [e for e in range(E) if P[k][e] in model][0]
        net.append(pairs[e])
    oc = [c for c in range(n) if O[c] in model][0]
    bad = [x for x in allin if run(net, oc, x) != want[x]]
    say('iter %d |inputs|=%d clauses=%d SAT; network fails %d/%d inputs' % (it, len(cur), len(cl), len(bad), len(allin)))
    if not bad:
        s = 'FOUND n=%d m=%d out=%d: ' % (n, m, oc) + ' '.join('(%d,%d)' % p for p in net)
        say(s)
        open('logs/FOUND_%s.txt' % args.tag, 'w').write('n=%d out=%d\n' % (n, oc) + ' '.join('(%d,%d)' % p for p in net) + '\n')
        break
    cur += random.sample(bad, min(args.add, len(bad)))

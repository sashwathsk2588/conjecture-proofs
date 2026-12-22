#!/usr/bin/env python3
"""Exact SAT completion of partially fixed 31-comparator median networks (n=13).

A "template" is a list of m slots, each a fixed comparator or None (free).
cadical decides whether the free slots and the output channel can be chosen so
that the network is correct on ALL inputs of weight 6 and 7.  The fixed
comparators before the first free slot are simulated; of the resulting states
only the maximal ones that must give 0 and the minimal ones that must give 1
are kept (enough, because the rest of the network is monotone).
Symmetry breaking: none in lns mode.  In prefix mode (free slots form a suffix)
two rules are used.  Given any completion, delete suffix comparators that have no
path to the output, pad with copies of the last one, and reorder commuting
neighbours by pair index: the result is still a completion, obeys (S1) adjacent
disjoint comparators are in pair order, and (S2) the last one touches the output.
So in both modes UNSAT means: no completion of that template exists.

Modes
  lns     templates from base networks: a 32-comparator network with one
          comparator deleted, or a 31-comparator near miss, with w slots freed
  prefix  templates from a beam search for prefixes with few states
Usage
  sat_lns.py lns    --seconds S --nets FILE [FILE...] [--seed K] [--tag T]
  sat_lns.py prefix --seconds S [--seed K] [--tag T]
"""
import argparse, glob, os, random, re, subprocess, time

N, M = 13, 31
ap = argparse.ArgumentParser()
ap.add_argument('mode', choices=['lns', 'prefix'])
ap.add_argument('--seconds', type=float, default=3000)
ap.add_argument('--nets', nargs='*', default=[])
ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--solve-limit', type=int, default=60)
ap.add_argument('--tag', default=None)
ap.add_argument('--cadical', default=os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/cadical'))
args = ap.parse_args()
os.chdir(os.path.dirname(os.path.abspath(__file__)))
tag = args.tag or args.mode
rng = random.Random(args.seed)
PAIRS = [(i, j) for i in range(N) for j in range(i + 1, N)]
T0 = time.time()
log = open('logs/satx_%s.log' % tag, 'a')


def say(s):
    log.write('[%6.0fs] %s\n' % (time.time() - T0, s))
    log.flush()


INPUTS = [x for x in range(1 << N) if bin(x).count('1') in (6, 7)]


def step(x, i, j):
    # channel i gets the AND, channel j the OR: move a lone 1 from i to j
    if (x >> i) & 1 and not (x >> j) & 1:
        return x ^ (1 << i) ^ (1 << j)
    return x


def apply(states, c):
    i, j = c
    return {(step(x, i, j), w) for x, w in states}


def reduce_states(states):
    zero = sorted((x for x, w in states if w == 0), key=lambda x: -bin(x).count('1'))
    one = sorted((x for x, w in states if w == 1), key=lambda x: bin(x).count('1'))
    keep0, keep1 = [], []
    for x in zero:
        if not any(x & y == x for y in keep0):
            keep0.append(x)
    for x in one:
        if not any(x & y == y for y in keep1):
            keep1.append(x)
    return [(x, 0) for x in keep0] + [(x, 1) for x in keep1]


START = {(x, 1 if bin(x).count('1') >= 7 else 0) for x in INPUTS}


def verify(net, out):
    for x, w in START:
        for i, j in net:
            x = step(x, i, j)
        if (x >> out) & 1 != w:
            return False
    return True


def solve(template, limit):
    first = next(k for k in range(M) if template[k] is None)
    states = START
    for c in template[:first]:
        states = apply(states, c)
    states = reduce_states(states)
    nv = 0

    def new():
        nonlocal nv
        nv += 1
        return nv

    cl = []

    def exactly_one(vs):
        cl.append(list(vs))
        for a in range(len(vs)):
            for b in range(a + 1, len(vs)):
                cl.append([-vs[a], -vs[b]])

    P, A, B = {}, {}, {}
    for k in range(first, M):
        if template[k] is not None:
            continue
        P[k] = [new() for _ in PAIRS]
        exactly_one(P[k])
        A[k] = [new() for _ in range(N)]
        B[k] = [new() for _ in range(N)]
        for c in range(N):
            for var, side in ((A[k][c], 0), (B[k][c], 1)):
                ps = [P[k][e] for e, p in enumerate(PAIRS) if p[side] == c]
                cl.append([-var] + ps)
                cl.extend([-p, var] for p in ps)
    O = [new() for _ in range(N)]
    exactly_one(O)
    if args.mode == 'prefix':
        # (S1) adjacent disjoint comparators commute: order them by pair index
        for k in range(first, M - 1):
            for e1, (a, b) in enumerate(PAIRS):
                for e2, (c, d) in enumerate(PAIRS[:e1]):
                    if len({a, b, c, d}) == 4:
                        cl.append([-P[k][e1], -P[k + 1][e2]])
        # (S2) the last comparator touches the output channel
        for c in range(N):
            cl.append([-O[c], A[M - 1][c], B[M - 1][c]])
    TRUE = new()
    cl.append([TRUE])
    for x, want in states:
        v = [TRUE if (x >> c) & 1 else -TRUE for c in range(N)]
        for k in range(first, M):
            if template[k] is not None:
                i, j = template[k]
                a, b = v[i], v[j]
                lo, hi = new(), new()
                cl.extend([[-lo, a], [-lo, b], [lo, -a, -b], [-hi, a, b], [hi, -a], [hi, -b]])
                v[i], v[j] = lo, hi
                continue
            L, H, mn, mx = new(), new(), new(), new()
            w = [new() for _ in range(N)]
            for c in range(N):
                a, b, u = A[k][c], B[k][c], v[c]
                cl.extend([[-a, -L, u], [-a, L, -u], [-b, -H, u], [-b, H, -u],
                           [-a, -w[c], mn], [-a, w[c], -mn], [-b, -w[c], mx], [-b, w[c], -mx],
                           [a, b, -w[c], u], [a, b, w[c], -u]])
            cl.extend([[-mn, L], [-mn, H], [mn, -L, -H], [-mx, L, H], [mx, -L], [mx, -H]])
            v = w
        for c in range(N):
            cl.append([-O[c], v[c] if want else -v[c]])
    path = 'logs/_tmp_%s.cnf' % tag
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(cl)))
        f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
    r = subprocess.run([args.cadical, '-q', '-t', str(limit), path], capture_output=True, text=True)
    if 's UNSATISFIABLE' in r.stdout:
        return 'UNSAT', len(states), None
    if 's SATISFIABLE' not in r.stdout:
        return 'UNKNOWN', len(states), None
    model = {int(t) for line in r.stdout.splitlines() if line.startswith('v') for t in line.split()[1:]}
    net = [template[k] if template[k] is not None else
           next(PAIRS[e] for e in range(len(PAIRS)) if P[k][e] in model) for k in range(M)]
    out = next(c for c in range(N) if O[c] in model)
    assert verify(net, out), 'solver model fails brute-force check'
    return 'SAT', len(states), (net, out)


def found(sol):
    net, out = sol
    with open('logs/FOUND_%s.txt' % tag, 'w') as f:
        f.write('n=13 out=%d\n' % out + ' '.join('(%d,%d)' % c for c in net) + '\n')
    say('FOUND out=%d %s' % (out, net))


def read_nets():
    nets = []
    for pat in args.nets:
        for fn in glob.glob(pat):
            for line in open(fn):
                if line.startswith('#'):
                    continue
                if 'NET' in line:
                    if 'n=13' not in line:
                        continue
                    line = line.split(':', 1)[1]
                c = [(int(a), int(b)) for a, b in re.findall(r'\((\d+),(\d+)\)', line)]
                if len(c) in (31, 32):
                    nets.append(c)
                elif c and 'NET' not in line:
                    nets.append(('frag', fn, c))
    # files that list a network over several lines
    whole, frags = [c for c in nets if isinstance(c, list)], {}
    for t in nets:
        if isinstance(t, tuple):
            frags.setdefault(t[1], []).extend(t[2])
    return whole + [c for c in frags.values() if len(c) in (31, 32)]


stats = {}


def record(key, res, nst, dt):
    s = stats.setdefault(key, {'SAT': 0, 'UNSAT': 0, 'UNKNOWN': 0})
    s[res] += 1


def summary():
    say('summary ' + '; '.join('%s: %s' % (k, stats[k]) for k in sorted(stats)))


if args.mode == 'lns':
    nets = read_nets()
    say('lns start: %d base networks, seed=%d' % (len(nets), args.seed))
    w, it = 7, 0
    while time.time() - T0 < args.seconds:
        it += 1
        base = list(rng.choice(nets))
        while len(base) > M:
            del base[rng.randrange(len(base))]
        # free slots only from position low on, so that few states reach them
        low = rng.randrange(9, max(10, M - w))
        kind = rng.choice(['window', 'random', 'cone'])
        if kind == 'window':
            a = rng.randrange(low, M - w + 1)
            free = set(range(a, a + w))
        elif kind == 'random':
            free = set(rng.sample(range(low, M), w))
        else:  # comparators touching a small set of channels
            ch = set(rng.sample(range(N), 2))
            cand = [k for k in range(low, M) if ch & set(base[k])]
            while len(cand) < w:
                k = rng.randrange(low, M)
                if k not in cand:
                    cand.append(k)
            free = set(rng.sample(cand, w))
        tmpl = [None if k in free else base[k] for k in range(M)]
        t = time.time()
        res, nst, sol = solve(tmpl, args.solve_limit)
        record('w=%d' % w, res, nst, time.time() - t)
        if res == 'SAT':
            found(sol)
            break
        dt = time.time() - t
        if it <= 5 or it % 20 == 0:
            say('it=%d w=%d last=%s states=%d dt=%.1f' % (it, w, res, nst, dt))
            summary()
        # steer the neighbourhood size towards solves of 2 to 20 seconds
        if res == 'UNSAT' and dt < 3 and rng.random() < 0.3:
            w = min(w + 1, 16)
        elif res == 'UNKNOWN' or dt > 20:
            w = max(w - 1, 5)
    summary()
    say('END')
else:
    say('prefix start seed=%d' % args.seed)
    seen_templates = 0
    while time.time() - T0 < args.seconds:
        depth = rng.choice([20, 21, 22, 23])
        width = rng.choice([8, 16, 32])
        beam = [([], START)]
        for d in range(depth):
            if time.time() - T0 >= args.seconds:
                break
            cand = {}
            for pref, st in beam:
                for c in PAIRS:
                    s2 = apply(st, c)
                    if s2 == st:
                        continue
                    key = frozenset(s2)
                    if key not in cand:
                        cand[key] = (pref + [c], s2)
            ranked = sorted(cand.values(), key=lambda t: (len(t[1]), rng.random()))
            beam = ranked[:width]
        if len(beam[0][0]) < depth:
            break
        for pref, st in rng.sample(beam, min(4, len(beam))):
            if time.time() - T0 >= args.seconds:
                break
            tmpl = pref + [None] * (M - depth)
            t = time.time()
            res, nst, sol = solve(tmpl, args.solve_limit * 2)
            record('depth=%d' % depth, res, nst, time.time() - t)
            seen_templates += 1
            say('depth=%d width=%d raw_states=%d reduced=%d -> %s dt=%.1f' % (depth, width, len(st), nst, res, time.time() - t))
            if res == 'SAT':
                found(sol)
                break
        summary()
        if 'SAT' in str(res) and res == 'SAT':
            break
    say('END templates=%d' % seen_templates)

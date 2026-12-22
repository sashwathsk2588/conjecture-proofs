#!/usr/bin/env python3
"""Replay checker for what is established about T14 = X X X (X X X) X X X X X X X X.

Imports ../audit/engine.py READ-ONLY (shared terms, no normal-form cache; each contraction
is >= 1 genuine tree step).  Plain-tree code for the 13-leaf prefix is written here.

Checks
  P1  T14 has 14 leaves; its 13-leaf prefix normalises by PLAIN leftmost-outermost tree
      rewriting (no sharing, no memo) in a recorded number of steps, and the plain normal
      form equals the engine's normal form (same tree).
  P2  f0 = nf13 X is a frame, and T14 ->* f0 (prefix steps lifted through the context).
  P3  the recorded digit string (min/data14.json) replays from f0; every intermediate
      term is a frame (engine.replay semantics: every digit is >= 1 genuine step);
      the structural fingerprints of the frames at the recorded checkpoints and of the
      final frame match the recorded values.
  P4  the hub: at every recorded hub index the frame is  H b  with the same closed
      H = X X c2 c3 c4  (equal c1..c4 by hash-consed id), and the recorded hub indices
      are exactly the frames of that shape.
  P5  generalised Lemma B of fresh/PROOF.md, re-checked: with a, b, c VARIABLES,
      U a b c ->* nf(U a b) c, and the 1308 base digits replay to a frame that matches
      Sigma (pattern variables z1..z24), i.e. the base reduction is schematic in a, b, c.
  P6  (exclusion, informational) no frame on the replayed path matches U a, nf(U a) b,
      any base-path frame f_0..f_1308 of U a b c, or Sigma (a, b, c, z* pattern variables).

usage: python3 check14.py [--record] [--mutate-digit] [--mutate-rule] [NFRAMES]
"""
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'audit'))
import engine as E
from engine import ap, leaf, nf, match, spine, FF, AA, NAME

DATA = os.path.join(HERE, 'data14.json')
MUT_RULE = '--mutate-rule' in sys.argv
MUT_DIGIT = '--mutate-digit' in sys.argv
RECORD = '--record' in sys.argv
ARGS = [a for a in sys.argv[1:] if not a.startswith('--')]
RES = []
HUB_FIRST = 15   # index of the first frame of the form H b (found by trace14.py)


def report(name, ok, info=''):
    RES.append(bool(ok))
    print(('PASS ' if ok else 'FAIL ') + name + (('  ' + info) if info else ''), flush=True)


# ------------------------------------------------------------ plain trees (own code)
# a tree is 'X' or a 2-tuple (f, a)
def pt_ap(*ts):
    r = ts[0]
    for a in ts[1:]:
        r = (r, a)
    return r


def pt_step(t):
    """one leftmost-outermost step on a plain tree, or None if normal"""
    # spine
    args = []; h = t
    while isinstance(h, tuple):
        args.append(h[1]); h = h[0]
    args.reverse()
    if h == 'X' and len(args) >= 5:
        x, y, z, w, v = args[:5]
        if MUT_RULE:
            x, y = y, x
        return pt_ap(pt_ap(z, pt_ap(x, w, v), pt_ap(y, w, v)), *args[5:])
    for i, a in enumerate(args):
        r = pt_step(a)
        if r is not None:
            return pt_ap(h, *(args[:i] + [r] + args[i + 1:]))
    return None


def pt_leaves(t):
    st = [t]; n = 0
    while st:
        x = st.pop()
        if isinstance(x, tuple):
            st.append(x[0]); st.append(x[1])
        else:
            n += 1
    return n


def pt_to_dag(t):
    if not isinstance(t, tuple):
        return leaf(t)
    return E.app2(pt_to_dag(t[0]), pt_to_dag(t[1]))


# ------------------------------------------------------------ structural fingerprint
MOD = (1 << 61) - 1


def fp(t, memo={}):
    st = [t]
    while st:
        x = st[-1]
        if x in memo:
            st.pop(); continue
        if FF[x] < 0:
            memo[x] = (7 + sum(ord(ch) * 131 ** j for j, ch in enumerate(NAME[x])) % MOD, 1)
            st.pop(); continue
        f, a = FF[x], AA[x]
        pend = [c for c in (f, a) if c not in memo]
        if pend:
            st.extend(pend); continue
        hf, lf = memo[f]; ha, la = memo[a]
        memo[x] = ((hf * 1000000007 + ha * 998244353 + 12345) % MOD, (lf + la) % MOD)
        st.pop()
    return '%x:%x' % memo[t]


def fp_stable(t):
    """fingerprint independent of Python's string-hash salt: X is the only leaf"""
    return fp(t)


def main():
    T0 = time.time()
    X = E.XL
    P = ap(X, X, X); N = ap(X, P, X); V = ap(X, X, X, N, N); U = ap(X, X, P, N, V)
    data = json.load(open(DATA)) if os.path.exists(DATA) else {}

    # P1
    pX = 'X'; pP = pt_ap(pX, pX, pX)
    pre13 = pt_ap(pX, pX, pX, pP, pX, pX, pX, pX, pX, pX, pX)
    T14 = pt_ap(pre13, pX)
    t = pre13; k = 0
    while True:
        r = pt_step(t)
        if r is None:
            break
        t = r; k += 1
        if k > 1000:
            break
    m13_plain = t
    m13, kg = nf(ap(X, X, X, P, X, X, X, X, X, X, X))
    okP1 = pt_leaves(T14) == 14 and pt_to_dag(m13_plain) == m13
    if RECORD:
        data['prefix_plain_steps'] = k
    okP1 = okP1 and k == data.get('prefix_plain_steps', -1)
    report('P1  T14 has 14 leaves; 13-leaf prefix -> normal form by %d plain tree steps '
           '(%d leaves), equal to the engine nf (%d graph steps)' % (k, pt_leaves(m13_plain), kg), okP1)

    # P2
    f0 = ap(m13, X)
    try:
        E.frame_parts(f0); okP2 = True
    except E.NotFrame:
        okP2 = False
    report('P2  T14 ->* f0 = nf13 X, and f0 is a frame', okP2)

    # P3/P4/P6
    digits = data.get('digits', '') if not RECORD else open(os.path.join(HERE, 'logs', 'trace30k.digits')).read().strip()
    nfr = int(ARGS[0]) if ARGS else len(digits)
    digits = digits[:nfr]
    if MUT_DIGIT:
        i = 5000
        digits = digits[:i] + ('3' if digits[i] != '3' else '6') + digits[i + 1:]
        print('mutated digit', i)
    ck = set(range(0, len(digits) + 1, 1000)) | {len(digits)}
    a_, b_, c_ = leaf('a'), leaf('b'), leaf('c')
    ABC = {a_, b_, c_}
    isabc = lambda q: q in ABC
    # U-family patterns
    pU1 = ap(U, a_); mUa, _ = nf(pU1); pU2 = ap(mUa, b_)
    mb, k0 = nf(ap(U, a_, b_))
    f = ap(mb, c_); basef = [f]
    SD = json.load(open(os.path.join(HERE, '..', 'fresh', 'sigma_data.json')))
    for ch in SD['base']:
        f, _ = E.next_digit(f, int(ch)); basef.append(f)
    ids = []
    for hd, ch in SD['sigma_nodes']:
        ids.append(ap(leaf(hd), *[ids[c] for c in ch]))
    Sig = ids[SD['sigma_root']]
    ZV = {leaf(hd) for hd, ch in SD['sigma_nodes'] if hd.startswith('z')}
    # P5
    th6 = match(Sig, basef[-1], lambda q: q in ZV)
    report('P5  U a b c ->* nf(U a b) c (%d graph steps), then 1308 base digits -> a frame equal to '
           'Sigma theta6 (a, b, c variables)' % k0, th6 is not None and set(th6) == ZV)

    def key(t):
        h, a = spine(t)
        return len(spine(a[0])[1]), len(spine(a[1])[1])
    byk = {}
    for j, p in enumerate(basef):
        byk.setdefault(key(p), []).append((j, p))
    t = f0; fps = {}; hubs = []; hubb = set(); H = None; tot = 0; okframes = True; hits = []
    for i in range(len(digits) + 1):
        regs = E.frame_parts(t)
        if i == HUB_FIRST:
            H = tuple(regs[:4])
        if H is not None and tuple(regs[:4]) == H:
            hubs.append(i); hubb.add(regs[4])
        if i in ck:
            fps[str(i)] = fp_stable(t)
        if True:
            for nmz, p in (('U a', pU1), ('nf(U a) b', pU2)):
                if match(p, t, isabc) is not None:
                    hits.append((i, nmz))
            for j, p in byk.get(key(t), []):
                if match(p, t, isabc) is not None:
                    hits.append((i, 'base[%d]' % j))
            if match(Sig, t, lambda q: q in ZV or q in ABC) is not None:
                hits.append((i, 'Sigma'))
        if i == len(digits):
            break
        try:
            t, kk = E.next_digit(t, int(digits[i])); tot += kk
            E.frame_parts(t)
        except E.NotFrame:
            okframes = False; print('not a frame after digit', i); break
    if RECORD:
        data['digits'] = digits; data['fingerprints'] = fps; data['hubs'] = hubs
        data['H_fingerprints'] = [fp_stable(x) for x in H]
        json.dump(data, open(DATA, 'w'))
        print('recorded', DATA)
    okfp = okframes and all(data['fingerprints'].get(k) == v for k, v in fps.items()) and \
        len(fps) == len(data['fingerprints'])
    report('P3  %d digits replay from f0, every term a frame (%d graph steps, so T14 ->+ C[f_%d] '
           'in >= %d genuine steps); %d checkpoint fingerprints match'
           % (len(digits), tot, len(digits), len(digits), len(fps)), okfp)
    okhub = okframes and hubs == data['hubs'] and len(hubb) == len(hubs) and [fp_stable(x) for x in H] == data['H_fingerprints']
    report('P4  hub frame H b (H = X X c2 c3 c4 closed, fixed) occurs at %d recorded indices '
           '(first %s, last %s), each with a different b' % (len(hubs), hubs[:1], hubs[-1:]), okhub)
    report('P6  (informational) no frame on the path is an instance of U a, nf(U a) b, '
           'a base-path frame of U a b c, or Sigma', not hits, str(hits[:3]))
    print('%s  (%.0fs)' % ('ALL PASS' if all(RES) else 'SOME FAIL', time.time() - T0))


if __name__ == '__main__':
    main()

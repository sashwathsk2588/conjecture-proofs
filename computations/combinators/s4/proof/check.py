#!/usr/bin/env python3
"""Independent checker for the S4 reduction lemmas in PROOF.md.

Plain tree rewriting from the rule alone:   X x y z w v  ->  z (x w v) (y w v).
No memoisation, no sharing, no normal-form evaluator.  Terms are nested pairs (f, a);
leaves are 'X' or a variable name (any other string).  Variables never reduce.

A certificate for "t ->+ C[s]" is a list of (k, i): perform k root (head) steps on the
current term, then move to argument i of its spine.  Every head step is a genuine S4 step
at the position of the current subterm, so replaying a certificate is a reduction
t ->* C[s'] where s' is the subterm reached; the checker then compares s' with s.
"""
import sys
sys.setrecursionlimit(100000)

# ---------- terms ----------
def ap(*ts):
    r = ts[0]
    for a in ts[1:]:
        r = (r, a)
    return r

def spine(t):
    args = []
    while isinstance(t, tuple):
        t, a = t
        args.append(a)
    return t, args[::-1]

def head_step(t):
    """one root step if the spine head is X with >= 5 arguments, else None"""
    h, args = spine(t)
    if h != 'X' or len(args) < 5:
        return None
    x, y, z, w, v = args[:5]
    return ap(z, ap(x, w, v), ap(y, w, v), *args[5:])

def leaves(t):
    n, st = 0, [t]
    while st:
        u = st.pop()
        if isinstance(u, tuple):
            st.extend(u)
        else:
            n += 1
    return n

def parse(s, env):
    """application is left-associative; tokens: X, single lowercase variables, names in env
    written as {name}, parentheses."""
    toks, i = [], 0
    while i < len(s):
        ch = s[i]
        if ch.isspace():
            i += 1
        elif ch in '()':
            toks.append(ch); i += 1
        elif ch == '{':
            j = s.index('}', i); toks.append(('name', s[i + 1:j])); i = j + 1
        elif ch == 'X' or ch.islower():
            toks.append(ch); i += 1
        else:
            raise ValueError(ch)
    pos = 0
    def atom():
        nonlocal pos
        tk = toks[pos]; pos += 1
        if tk == '(':
            t = term(); assert toks[pos] == ')'; pos += 1; return t
        if isinstance(tk, tuple):
            return env[tk[1]]
        return tk
    def term():
        t = atom()
        while pos < len(toks) and toks[pos] != ')':
            t = (t, atom())
        return t
    t = term(); assert pos == len(toks)
    return t

def replay(t, cert):
    steps = 0
    for k, i in cert:
        for _ in range(k):
            t2 = head_step(t)
            if t2 is None:
                raise AssertionError('no head redex where the certificate wants one')
            t = t2; steps += 1
        h, args = spine(t)
        t = args[i]
    return t, steps

# ---------- named terms (PROOF.md section 1) ----------
E = {}
def d(name, s):
    E[name] = parse(s, E)
d('P', 'X X X')
d('N', 'X {P} X')
d('V', 'X X X {N} {N}')
d('U', 'X X {P} {N} {V}')
d('t1', '{P} {V} a')            # = X X X V a
d('t2', 'X {t1} b')
d('t4', '{V} {t2} c')
d('t5', 'X b {t4}')
d('t6', 'X a {t5}')
d('t7', 'X {N} {t6}')
d('t8', 'X {t7} {t6}')
d('t9', 'X a {t5} {t8} {t5}')
d('t10', 'X {P} X {t8} {t5}')
d('t11', 'X {t6} {t10}')
d('S0', 'X a {t5} {t11} {t9}')
d('R0', 'a {t2} c')

def Theta(S, R):
    return ap(E['V'], E['t2'], 'c',
              ap('X', S, ap('X', E['N'], E['t6'], ap('X', E['t5'], S), R)),
              ap('X', 'a', E['t5'], ap('X', E['t5'], S), R))

def match_theta(t):
    """if t = Theta(S,R) syntactically, return (S,R), else None"""
    h, args = spine(t)
    if h != 'X' or len(args) != 8:
        return None
    if args[:6] != spine(ap(E['V'], E['t2'], 'c'))[1]:
        return None
    A, B = args[6], args[7]
    hA, aA = spine(A); hB, aB = spine(B)
    if hA != 'X' or len(aA) != 2 or hB != 'X' or len(aB) != 4:
        return None
    S, R = aA[0], aB[3]
    return (S, R) if Theta(S, R) == t else None

def has_var(t, v):
    st = [t]
    while st:
        u = st.pop()
        if u == v:
            return True
        if isinstance(u, tuple):
            st.extend(u)
    return False

ok_all = True
def report(name, ok, info=''):
    global ok_all
    ok_all &= ok
    print(('PASS ' if ok else 'FAIL ') + name + ('  ' + info if info else ''))

# ---------- Lemma G (gadgets), one root step each, schematic ----------
x, y, z, u = 'x', 'y', 'z', 'u'
report('G1  t5 x y z -> x (b y z) (t4 y z)',
       head_step(ap(E['t5'], x, y, z)) == ap(x, ap('b', y, z), ap(E['t4'], y, z)))
report('G2  N u y z -> u (P y z) (X y z)',
       head_step(ap(E['N'], u, y, z)) == ap(u, ap(E['P'], y, z), ap('X', y, z)))
report('G3  P u y z -> u (X y z) (X y z)',
       head_step(ap(E['P'], u, y, z)) == ap(u, ap('X', y, z), ap('X', y, z)))

# ---------- Lemma 0: U a b c ->+ C[Theta(S0, R0)] ----------
cert0 = [(16, 1), (0, 1), (0, 3), (4, 3)]
s, n = replay(ap(E['U'], 'a', 'b', 'c'), cert0)
report('L0  U a b c ->+ C[Theta(S0,R0)]', s == Theta(E['S0'], E['R0']), '(%d steps)' % n)

# ---------- Lemmas 1-3: Theta steps, schematic in a, b, c and in the variable r ----------
certs = [
    [(23, 6), (4, 2), (2, 3), (4, 3)],
    [(23, 6), (4, 3), (3, 1), (4, 2), (2, 3), (4, 3)],
    [(23, 1), (0, 1), (0, 2), (0, 1), (0, 3), (0, 2), (0, 1), (0, 1), (0, 1), (4, 2), (3, 2),
     (0, 3), (23, 0), (0, 1), (0, 1), (4, 3), (5, 3), (2, 3), (4, 3)],
]
S, R = E['S0'], 'r'
for k, cert in enumerate(certs, 1):
    s, n = replay(Theta(S, R), cert)
    m = match_theta(s)
    if m is None:
        report('L%d  Theta(S%d,R%d) ->+ C[Theta(..)]' % (k, k - 1, k - 1), False)
        break
    S1, R1 = m
    hS, aS = spine(S1)
    shape = hS == 'X' and len(aS) == 4 and aS[:3] == ['b', E['t4'], E['t9']]
    report('L%d  Theta(S%d,R%d) ->+ C[Theta(S%d,R%d)], S%d = t5 t9 D%d' % (k, k - 1, k - 1, k, k, k, k),
           shape, '(%d steps; leaves S%d=%d R%d=%d; r occurs in S%d: %s)'
           % (n, k, leaves(S1), k, leaves(R1), k, has_var(S1, 'r')))
    S, R = S1, R1

# sanity: the same certificates with r := R0 reproduce the concrete chain from Lemma 0
def subst(t, v, s):
    if t == v:
        return s
    if isinstance(t, tuple):
        return (subst(t[0], v, s), subst(t[1], v, s))
    return t
S, R = E['S0'], E['R0']
for k, cert in enumerate(certs, 1):
    s, n = replay(Theta(S, R), cert)
    m = match_theta(s)
    report('L%d with r := R0 (concrete chain from U a b c)' % k, m is not None)
    if m is None:
        break
    S, R = m

print('ALL PASS' if ok_all else 'SOME CHECK FAILED')
sys.exit(0 if ok_all else 1)

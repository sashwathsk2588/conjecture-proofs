"""Exploration library (NOT the checker). Hash-consed normal forms: node id -> (head, args tuple of ids).
head is 'X' or a variable name.  apply with memo and budget."""
import sys
sys.setrecursionlimit(10**6)

class Budget(Exception):
    pass

NODES = []          # id -> (head, args)
TABLE = {}          # (head,args) -> id
def mk(h, args):
    key = (h, args)
    i = TABLE.get(key)
    if i is None:
        i = len(NODES); NODES.append(key); TABLE[key] = i
    return i

X = mk('X', ())
def var(n): return mk(n, ())

class Ev:
    def __init__(self, budget=10**5, memo=None):
        self.memo = {} if memo is None else memo
        self.budget = budget
        self.steps = 0
        self.depth = 0
        self.maxdepth = 0
    def apply(self, u, b):
        h, args = NODES[u]
        if h != 'X' or len(args) < 4:
            return mk(h, args + (b,))
        key = (u, b)
        r = self.memo.get(key)
        if r is not None:
            if r == -1:
                raise Budget('loop')
            return r
        self.steps += 1
        if self.steps > self.budget:
            raise Budget('budget')
        self.memo[key] = -1
        self.depth += 1
        if self.depth > self.maxdepth: self.maxdepth = self.depth
        try:
            c1, c2, c3, c4 = args
            r = self.apply(self.apply(c3, self.apply(self.apply(c1, c4), b)), self.apply(self.apply(c2, c4), b))
        except Budget:
            del self.memo[key]
            self.depth -= 1
            raise
        self.depth -= 1
        self.memo[key] = r
        return r
    def app(self, *us):
        r = us[0]
        for a in us[1:]: r = self.apply(r, a)
        return r

_LC = {}
def leaves(u):
    r = _LC.get(u)
    if r is None:
        r = 1 + sum(leaves(a) for a in NODES[u][1]); _LC[u] = r
    return r

def show(u, names=None):
    if names and u in names: return names[u]
    h, args = NODES[u]
    if not args: return h
    return h + ' ' + ' '.join(show(a, names) if not NODES[a][1] or (names and a in names) else '(' + show(a, names) + ')' for a in args)

def parse(s):
    s = s.replace(' ', '')
    pos = 0
    def atom():
        nonlocal pos
        c = s[pos]
        if c == '(':
            pos += 1; t = term(); assert s[pos] == ')'; pos += 1; return t
        pos += 1
        return ('T', c)
    def term():
        t = atom()
        while pos < len(s) and s[pos] != ')':
            t = ('A', t, atom())
        return t
    return term()

def nf_of(t, ev):
    if t[0] == 'T':
        return mk(t[1], ())
    return ev.apply(nf_of(t[1], ev), nf_of(t[2], ev))

def nf_enum(N):
    NF = {1: [X]}
    for n in range(2, N + 1):
        out = []
        def rec(prefix, remaining, k):
            if remaining == 0:
                if prefix: out.append(mk('X', tuple(prefix)))
                return
            if k == 4: return
            for m in range(1, remaining + 1):
                for a in NF[m]:
                    rec(prefix + [a], remaining - m, k + 1)
        rec([], n - 1, 0)
        NF[n] = out
    return NF

def subterms(u):
    acc = set(); st = [u]
    while st:
        x = st.pop()
        if x in acc: continue
        acc.add(x); st.extend(NODES[x][1])
    return acc

def shows(u, names=None, lim=120):
    out=[]; budget=[lim]
    def go(x, paren):
        if budget[0] <= 0: out.append('...'); return
        if names and x in names: out.append(names[x]); budget[0]-=len(names[x]); return
        h,args=NODES[x]
        if not args: out.append(h); budget[0]-=1; return
        if paren: out.append('(')
        out.append(h)
        for a in args:
            out.append(' '); go(a, True)
            if budget[0] <= 0: break
        if paren: out.append(')')
    go(u, False)
    return ''.join(out)

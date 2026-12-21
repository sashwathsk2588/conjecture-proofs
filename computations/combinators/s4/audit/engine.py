"""Independent S4 rewriting engine for the audit.  Written from the rule alone:

    X x y z w v  ->  z (x w v) (y w v)

Nothing is imported from the author's code.

Two representations:
  * frozen terms: hash-consed binary application nodes (ints).  Syntactic equality of
    terms is equality of ids.  Frozen nodes are never rewritten.
  * mutable graph: Python lists [f, a, done] (f, a are frozen ints or mutable lists).

Normalisation (nf) = graph reduction, innermost, IN PLACE on a private copy of the term:
  each contraction names one mutable node n whose spine is X with exactly 5 arguments and
  overwrites n with its contractum.  If n occurs k >= 1 times in the unfolded tree of the
  root (k >= 1 because n is reached from the root), this is exactly k tree rewrite steps at
  disjoint positions.  There is NO normal-form cache: the only memo tables are (i) the copy
  map used when thawing a frozen term into the private graph (preserves sharing), (ii) the
  syntactic predicate "this frozen node contains no redex" (a property of an immutable
  term, not a rewrite result), (iii) freezing a mutable graph back into hash-consed form,
  and (iv) the done flag on a mutable node, set only when its unfolding contains no redex
  (such a node can never be contracted later, so it never changes).
"""
import sys
sys.setrecursionlimit(10 ** 8)

# ---------------------------------------------------------------- frozen store
FF = []      # function child or -1 for leaf
AA = []      # argument child or -1
NAME = []    # leaf name or None
_INT = {}

def leaf(name):
    k = ('L', name)
    i = _INT.get(k)
    if i is None:
        i = len(FF); FF.append(-1); AA.append(-1); NAME.append(name); _INT[k] = i
    return i

def app2(f, a):
    k = (f, a)
    i = _INT.get(k)
    if i is None:
        i = len(FF); FF.append(f); AA.append(a); NAME.append(None); _INT[k] = i
    return i

def ap(*ts):
    r = ts[0]
    for a in ts[1:]:
        r = app2(r, a)
    return r

XL = leaf('X')

def spine(t):
    args = []
    while FF[t] >= 0:
        args.append(AA[t]); t = FF[t]
    return t, args[::-1]

_NORMAL = {}
def is_normal(t):
    """syntactic: the tree of t contains no redex.  Iterative post-order."""
    r = _NORMAL.get(t)
    if r is not None:
        return r
    st = [t]
    while st:
        x = st[-1]
        if x in _NORMAL:
            st.pop(); continue
        if FF[x] < 0:
            _NORMAL[x] = True; st.pop(); continue
        f, a = FF[x], AA[x]
        pend = [c for c in (f, a) if c not in _NORMAL]
        if pend:
            st.extend(pend); continue
        _NORMAL[x] = _NORMAL[f] and _NORMAL[a] and not frozen_is_redex(x)
        st.pop()
    return _NORMAL[t]

def frozen_is_redex(t):
    n = t
    for _ in range(5):
        if FF[n] < 0:
            return False
        n = FF[n]
    return FF[n] < 0 and NAME[n] == 'X'

# ---------------------------------------------------------------- mutable graph
STEPS = [0]

def _f(n):
    return n[0] if type(n) is list else FF[n]
def _a(n):
    return n[1] if type(n) is list else AA[n]
def _isleaf(n):
    return type(n) is not list and FF[n] < 0

def redex(n):
    """(x,y,z,w,v) if node n is X applied to exactly 5 arguments, else None"""
    args = []
    m = n
    for _ in range(5):
        if _isleaf(m):
            return None
        args.append(_a(m)); m = _f(m)
    if _isleaf(m) and NAME[m] == 'X':
        return args[4], args[3], args[2], args[1], args[0]
    return None

def thaw(t, memo):
    """copy the non-normal part of frozen t into fresh mutable nodes (sharing kept)"""
    if is_normal(t):
        return t
    r = memo.get(t)
    if r is None:
        r = [thaw(FF[t], memo), thaw(AA[t], memo), False]
        memo[t] = r
    return r

class Diverge(Exception):
    pass

LIMIT = [10 ** 9]

def norm(n):
    """innermost graph reduction of mutable node n, in place"""
    if type(n) is not list or n[2]:
        return
    while True:
        norm(n[0]); norm(n[1])
        r = redex(n)
        if r is None:
            n[2] = True
            return
        x, y, z, w, v = r
        # contract: overwrite node n with  z (x w v) (y w v)
        xwv = [[x, w, False], v, False]
        ywv = [[y, w, False], v, False]
        n[0] = [z, xwv, False]
        n[1] = ywv
        STEPS[0] += 1
        if STEPS[0] > LIMIT[0]:
            raise Diverge()

def freeze(n, memo):
    if type(n) is not list:
        return n
    k = id(n)
    r = memo.get(k)
    if r is None:
        r = app2(freeze(n[0], memo), freeze(n[1], memo))
        memo[k] = (r, n)   # keep n alive so id() stays unique
        return r
    return r[0]

def nf(t):
    """returns (normal form of frozen t, graph steps used).  t ->* nf(t), and ->+ iff steps>0"""
    if is_normal(t):
        return t, 0
    s0 = STEPS[0]
    g = thaw(t, {})
    norm(g)
    return freeze(g, {}), STEPS[0] - s0

# ---------------------------------------------------------------- substitution, matching
def subst(t, env, memo=None):
    if memo is None:
        memo = {}
    st = [t]
    while st:
        x = st[-1]
        if x in memo:
            st.pop(); continue
        if x in env:
            memo[x] = env[x]; st.pop(); continue
        if FF[x] < 0:
            memo[x] = x; st.pop(); continue
        f, a = FF[x], AA[x]
        pend = [c for c in (f, a) if c not in memo]
        if pend:
            st.extend(pend); continue
        memo[x] = app2(memo[f], memo[a]); st.pop()
    return memo[t]

def subterms(t):
    seen = set(); st = [t]
    while st:
        x = st.pop()
        if x in seen:
            continue
        seen.add(x)
        if FF[x] >= 0:
            st.append(FF[x]); st.append(AA[x])
    return seen

def match(p, t, isvar):
    """first-order matching; returns env with subst(p, env) == t (verified), else None"""
    env = {}; seen = set(); st = [(p, t)]
    while st:
        pp, tt = st.pop()
        if (pp, tt) in seen:
            continue
        seen.add((pp, tt))
        if isvar(pp):
            if pp in env:
                if env[pp] != tt:
                    return None
            else:
                env[pp] = tt
            continue
        if pp == tt:
            continue
        if FF[pp] < 0 or FF[tt] < 0:
            return None
        st.append((FF[pp], FF[tt])); st.append((AA[pp], AA[tt]))
    if subst(p, env) != t:
        return None
    return env

def fromjson_tree(j, memo=None):
    if isinstance(j, str):
        return leaf(j)
    return app2(fromjson_tree(j[0]), fromjson_tree(j[1]))

def leaves_count(t, memo=None):
    if memo is None:
        memo = {}
    st = [t]
    while st:
        x = st[-1]
        if x in memo:
            st.pop(); continue
        if FF[x] < 0:
            memo[x] = 1; st.pop(); continue
        f, a = FF[x], AA[x]
        pend = [c for c in (f, a) if c not in memo]
        if pend:
            st.extend(pend); continue
        memo[x] = memo[f] + memo[a]; st.pop()
    return memo[t]

def vars_of(t, isvar):
    return {x for x in subterms(t) if FF[x] < 0 and isvar(x)}

# ---------------------------------------------------------------- frames and digits
class NotFrame(Exception):
    pass

def frame_parts(t):
    h, args = spine(t)
    if not (FF[h] < 0 and NAME[h] == 'X' and len(args) == 5):
        raise NotFrame()
    return args

def next_digit(t, d):
    """one root step of frame t = X c1 c2 c3 c4 b, then the digit's subterm of a reduct.
    Returns (next frame, graph steps used including the root step)."""
    c1, c2, c3, c4, b = frame_parts(t)
    s = 1  # the root step  t -> c3 (c1 c4 b) (c2 c4 b)
    if d == 1:
        return ap(c1, c4), s
    if d == 4:
        return ap(c2, c4), s
    if d == 2:
        m, k = nf(ap(c1, c4)); return ap(m, b), s + k
    if d == 5:
        m, k = nf(ap(c2, c4)); return ap(m, b), s + k
    if d == 3:
        m, k = nf(ap(c1, c4, b)); return ap(c3, m), s + k
    if d == 6:
        m, k1 = nf(ap(c1, c4, b)); m2, k2 = nf(ap(c3, m)); m3, k3 = nf(ap(c2, c4, b))
        return ap(m2, m3), s + k1 + k2 + k3
    raise ValueError(d)

def replay(t, digits):
    tot = 0
    for ch in digits:
        t, k = next_digit(t, int(ch)); tot += k
        frame_parts(t)   # every intermediate (and the final) term must be a frame
    return t, tot

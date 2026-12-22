# Independent checker for a rewrite certificate (plain trees, no sharing, no memo, no apply recursion).
#   python3 cert_check.py CERT.json          check a certificate
#   python3 cert_check.py --mutation-test CERT.json   corrupt the certificate in several ways; each must be rejected
# Certificate (JSON):
#   {"claim": "...", "start": "<term>",
#    "steps": [{"pos": "LRL", "result": "<term>"}, ...],
#    "final": {"pos": "RL", "n": 1}}
# Terms are written with X, parentheses, left-associative application (spaces optional).  A position is a
# path from the root: L = function part, R = argument part.  A step contracts the node at `pos`, which must be
# X x y z w v (head X, exactly five arguments):  X x y z w v -> x y (z v) (w v), and `result` must be the whole
# term afterwards.  The last claim: the subterm at final.pos is syntactically  b (Q^n b)  with
#   Q = X X X X,  b = X (X X X) X Q Q   (both written out below from scratch).
import sys, json, copy

X = 'X'
def app(*ts):
    t = ts[0]
    for s in ts[1:]: t = (t, s)
    return t

def parse(s):
    s = s.replace(" ", ""); pos = [0]
    def atom():
        if s[pos[0]] == 'X': pos[0] += 1; return X
        assert s[pos[0]] == '(', "parse error at %d" % pos[0]
        pos[0] += 1; t = term(); assert s[pos[0]] == ')'; pos[0] += 1; return t
    def term():
        t = atom()
        while pos[0] < len(s) and s[pos[0]] != ')': t = (t, atom())
        return t
    t = term(); assert pos[0] == len(s), "trailing input"; return t

def show(t):
    if t == X: return "X"
    f, a = t
    return show(f) + ("X" if a == X else "(" + show(a) + ")")

def spine(t):
    args = []
    while isinstance(t, tuple): args.append(t[1]); t = t[0]
    return t, args[::-1]

def get(t, pos):
    for c in pos:
        assert isinstance(t, tuple), "position leaves the term"
        t = t[0] if c == 'L' else t[1]
    return t

def put(t, pos, new):
    if not pos: return new
    assert isinstance(t, tuple)
    if pos[0] == 'L': return (put(t[0], pos[1:], new), t[1])
    return (t[0], put(t[1], pos[1:], new))

def contract(t):
    h, args = spine(t)
    assert h == X and len(args) == 5, "no redex X x y z w v at this node"
    x, y, z, w, v = args
    return app(x, y, (z, v), (w, v))

def size(t): return 1 if t == X else size(t[0]) + size(t[1])

Q = app(X, X, X, X)
b = app(X, app(X, X, X), X, Q, Q)
def tn(n):
    a = b
    for _ in range(n): a = (Q, a)
    return (b, a)

def check(cert):
    cur = parse(cert["start"])
    for k, st in enumerate(cert["steps"]):
        assert set(st["pos"]) <= set("LR")
        new = put(cur, st["pos"], contract(get(cur, st["pos"])))
        assert new == parse(st["result"]), "step %d: recorded result is not the contractum" % (k + 1)
        cur = new
    f = cert["final"]
    assert get(cur, f["pos"]) == tn(f["n"]), "final subterm is not b (Q^n b) for n=%d" % f["n"]
    return size(parse(cert["start"])), len(cert["steps"]), f["n"]

def mutations(cert):
    out = []
    if cert["steps"]:
        c = copy.deepcopy(cert); c["steps"][0]["pos"] += "L"; out.append(("step-0 position moved", c))
        c = copy.deepcopy(cert); c["steps"][-1]["result"] = c["steps"][-1]["result"] + "X"; out.append(("last result has an extra X argument", c))
        c = copy.deepcopy(cert); del c["steps"][len(c["steps"]) // 2]; out.append(("a middle step deleted", c))
        c = copy.deepcopy(cert); c["steps"][0]["result"] = cert["start"]; out.append(("step-0 result = start term", c))
    c = copy.deepcopy(cert); c["final"]["n"] += 1; out.append(("claimed n too large", c))
    c = copy.deepcopy(cert); c["final"]["pos"] = c["final"]["pos"] + "L"; out.append(("final position moved", c))
    c = copy.deepcopy(cert); c["start"] = "X" + cert["start"]; out.append(("start term altered", c))
    return out

if __name__ == "__main__":
    if sys.argv[1] == "--mutation-test":
        data = json.load(open(sys.argv[2])); certs = data if isinstance(data, list) else [data]
        bad = 0; tried = 0
        for cert in certs:
            check(cert)
            for name, c in mutations(cert):
                tried += 1
                try: check(c); print("ACCEPTED (bad):", name); bad += 1
                except (AssertionError, IndexError) as e:
                    if len(certs) == 1: print("rejected:", name, "-", str(e)[:70])
        print(f"{tried} corrupted certificates tried, {bad} accepted")
        print("mutation test:", "FAILED" if bad else "all mutations rejected"); sys.exit(1 if bad else 0)
    cert = json.load(open(sys.argv[1]))
    if isinstance(cert, list):          # several certificates in one file
        res = [check(c) for c in cert]; starts = {parse(c["start"]) for c in cert}
        print(f"OK: {len(res)} certificates ({len(starts)} distinct start terms), start sizes {sorted(set(r[0] for r in res))} leaves, "
              f"{min(r[1] for r in res)}..{max(r[1] for r in res)} steps each, every final term contains b (Q^n b)"); sys.exit(0)
    n0, ns, n = check(cert)
    print(f"OK: start has {n0} leaves; {ns} rewrite steps, each verified as one S3 contraction at the stated position;")
    print(f"    the final term contains the subterm b (Q^{n} b) at position '{cert['final']['pos']}' (b (Q^n b) diverges: PROOF.md Lemma 4)")

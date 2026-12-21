"""Mutation tests: each mutated run must FAIL somewhere (or raise)."""
import sys, json, os, threading, io, contextlib, importlib, copy
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import engine as E
orig_load = json.load
def run(name, mut_sd=None, rule=None):
    def load(f):
        d = orig_load(f)
        if 'sigma_nodes' in d and mut_sd: mut_sd(d)
        return d
    json.load = load
    if rule:
        def norm(n, _o=E.norm):
            if type(n) is not list or n[2]: return
            while True:
                norm(n[0]); norm(n[1]); r = E.redex(n)
                if r is None: n[2] = True; return
                x, y, z, w, v = r
                n[0] = [z, [[y, w, False], v, False], False]; n[1] = [[x, w, False], v, False]
                E.STEPS[0] += 1
        E.norm = norm
    import audit; importlib.reload(audit)
    buf = io.StringIO(); sys.argv = ['audit.py', '0']
    def go():
        try:
            with contextlib.redirect_stdout(buf): audit.main()
        except BaseException as ex: buf.write('FAIL exception %s\n' % type(ex).__name__)
    th = threading.Thread(target=go); th.start(); th.join()
    out = buf.getvalue(); fails = [l for l in out.splitlines() if l.startswith('FAIL')]
    print('%-34s %s' % (name, ('caught: ' + fails[0][:90]) if fails else 'NOT CAUGHT'))
threading.stack_size(1 << 28)
def flip(s, i): return s[:i] + ('2' if s[i] != '2' else '5') + s[i+1:]
which = sys.argv[1]
if which == 'trans': run('trans digit 50 changed', lambda d: d.__setitem__('trans', flip(d['trans'], 50)))
if which == 'trans_last': run('trans last digit changed', lambda d: d.__setitem__('trans', flip(d['trans'], 111)))
if which == 'lc': run('lc_tail digit 30 changed', lambda d: d.__setitem__('lc_tail', flip(d['lc_tail'], 30)))
if which == 'base': run('base digit 700 changed', lambda d: d.__setitem__('base', flip(d['base'], 700)))
if which == 'sigma':
    def m(d):
        for i, (h, ch) in enumerate(d['sigma_nodes']):
            if h == 'c': d['sigma_nodes'][i] = ['b', ch]; break
    run('Sigma leaf c -> b', m)
if which == 'rule': run('rule with x,y swapped in contractum', rule=True)

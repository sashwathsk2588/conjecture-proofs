// Independent exhaustive check of normalisation for the combinator rule
//     X x y z w v -> x y (z v) (w v)
// Build:  clang++ -O3 -std=c++17 -o verify verify.cpp
// Run:    ./verify N K      (sizes 1..N, normal forms tabulated up to size K)
//         ./verify --nf     (terms on stdin, one per line; prints normal form)
// See README.md for the method and its justification.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <functional>
#include <iostream>
#include <pthread.h>
#include <string>
#include <vector>

typedef uint32_t u32;
typedef uint64_t u64;

static const u32 HI = 0x80000000u;          // marks a scratch node
static const u32 SIZE_CAP = 1000000000u;    // leaf counts saturate here
static const u64 STEP_BUDGET = 1000000;     // contractions per evaluation
static const u32 DEPTH_BUDGET = 20000;      // recursion depth per evaluation
static const u32 SCRATCH_CAP = 1u << 22;    // nodes per thread
static const int THREADS = 2;
static const int MAXN = 24;

static void die(const char *m) { fprintf(stderr, "FATAL: %s\n", m); exit(1); }
static inline u64 mix(u32 l, u32 r) {
    u64 h = ((u64)l << 32 | r) * 0x9E3779B97F4A7C15ull;
    return h ^ (h >> 29);
}

struct Node { u32 l, r, sz; uint8_t na; };

// ---------------- permanent store: hash-consed normal forms -------------
struct Perm {
    Node *nd = nullptr; u32 n = 0, cap = 0; u32 *tab = nullptr; u32 mask = 0;
    void init(u32 c, int bits) {
        cap = c; nd = (Node *)malloc((size_t)c * sizeof(Node));
        mask = (1u << bits) - 1; tab = (u32 *)calloc((size_t)1 << bits, 4);
        if (!nd || !tab) die("alloc perm");
        nd[0] = {0, 0, 1, 0}; n = 1;        // node 0 is X
    }
    // returns id or 0 when absent (an application is never node 0)
    u32 find(u32 l, u32 r, u32 &slot) const {
        u32 h = (u32)mix(l, r) & mask;
        while (u32 id = tab[h]) {
            if (nd[id].l == l && nd[id].r == r) return id;
            h = (h + 1) & mask;
        }
        slot = h; return 0;
    }
} P;

// ---------------- per-thread evaluator -----------------------------------
struct Eval {
    std::vector<Node> nd; std::vector<u64> tab; std::vector<u64> memoKey;
    std::vector<u32> memoVal, memoEp; std::vector<u32> imp, impEp;
    std::vector<u32> slotOf;
    u32 n = 0, epoch = 1, gen = 1; u64 steps = 0; bool fail = false; int why = 0;
    static const int TB = 23, MB = 20;
    void init() {
        nd.resize(SCRATCH_CAP); tab.assign(1u << TB, 0); memoKey.assign(1u << MB, 0);
        memoVal.assign(1u << MB, 0); memoEp.assign(1u << MB, 0);
        imp.assign(SCRATCH_CAP, 0); impEp.assign(SCRATCH_CAP, 0); slotOf.assign(SCRATCH_CAP, 0);
    }
    void reset() {
        n = 0; if (++epoch == 0) die("epoch wrap");
        if (++gen == 0) die("generation wrap");
    }
    // Drop every scratch node made after `mark`.  Removing entries from a
    // linear-probing table in reverse insertion order leaves it consistent.
    // The memo may name dropped nodes, so it is invalidated as a whole.
    void rollback(u32 mark) {
        while (n > mark) tab[slotOf[--n]] = 0;
        if (++gen == 0) die("generation wrap");
    }
    // call between independent evaluations: keeps each one's room near-full
    void trim(u32 mark) { if (n - mark > SCRATCH_CAP / 8) rollback(mark); }
    // at the end of a callback: keep the memo while the store is small
    void release(u32 mark) { if (n > mark && n > SCRATCH_CAP / 4) rollback(mark); }
    const Node &get(u32 id) const { return id & HI ? nd[id ^ HI] : P.nd[id]; }
    u32 cons(u32 l, u32 r) {
        u32 slot;
        if (!((l | r) & HI)) { if (u32 id = P.find(l, r, slot)) return id; }
        u32 h = (u32)mix(l, r) & ((1u << TB) - 1);
        for (;;) {
            u64 e = tab[h];
            if ((u32)(e >> 32) != epoch) break;
            u32 i = (u32)e;
            if (nd[i].l == l && nd[i].r == r) return i | HI;
            h = (h + 1) & ((1u << TB) - 1);
        }
        if (n >= SCRATCH_CAP) { fail = true; why = 1; return 0; }
        const Node &a = get(l), &b = get(r);
        u64 s = (u64)a.sz + b.sz;
        nd[n] = {l, r, (u32)std::min<u64>(s, SIZE_CAP), (uint8_t)std::min(a.na + 1, 5)};
        tab[h] = (u64)epoch << 32 | n; slotOf[n] = h;
        return n++ | HI;
    }
    // f and a are normal; result is the normal form of (f a)
    u32 apply(u32 f, u32 a, u32 depth) {
        if (fail) return 0;
        if (get(f).na != 4) return cons(f, a);
        u64 key = (u64)f << 32 | a;
        u32 h = (u32)mix(a, f) & ((1u << MB) - 1);
        if (memoEp[h] == gen && memoKey[h] == key) return memoVal[h];
        u32 s = get(f).r, f3 = get(f).l;
        u32 r = get(f3).r, f2 = get(f3).l;
        u32 q = get(f2).r, f1 = get(f2).l;
        u32 p = get(f1).r;
        u32 res = contract(p, q, r, s, a, depth);
        if (fail) return 0;
        memoEp[h] = gen; memoKey[h] = key; memoVal[h] = res;
        return res;
    }
    // X p q r s a  ->  p q (r a) (s a), all parts normal
    u32 contract(u32 p, u32 q, u32 r, u32 s, u32 a, u32 depth) {
        if (++steps > STEP_BUDGET) { fail = true; why = 2; return 0; }
        if (depth > DEPTH_BUDGET) { fail = true; why = 3; return 0; }
        u32 x = apply(p, q, depth + 1);
        u32 y = apply(r, a, depth + 1);
        u32 xy = apply(x, y, depth + 1);
        u32 z = apply(s, a, depth + 1);
        return apply(xy, z, depth + 1);
    }
    void begin() { steps = 0; fail = false; why = 0; }
    // copy a scratch term into the permanent store
    u32 import(u32 id) {
        if (!(id & HI)) return id;
        u32 i = id ^ HI;
        if (impEp[i] == epoch) return imp[i];
        u32 l = import(nd[i].l), r = import(nd[i].r), slot;
        u32 g = P.find(l, r, slot);
        if (!g) {
            if (P.n >= P.cap) die("permanent node cap reached");
            g = P.n++; P.nd[g] = {l, r, nd[i].sz, nd[i].na}; P.tab[slot] = g;
        }
        impEp[i] = epoch; imp[i] = g; return g;
    }
    void maybeReset() { if (n > SCRATCH_CAP / 4) reset(); }
};

static std::string show(const Eval &e, u32 id) {
    const Node &x = e.get(id);
    if (x.na == 0) return "X";
    std::string l = show(e, x.l), r = show(e, x.r);
    if (e.get(x.r).na) r = "(" + r + ")";
    return l + " " + r;
}

// ---------------- tables and counts --------------------------------------
struct Cls { u32 id, m; };
static std::vector<Cls> cls[MAXN][5];   // by term size and argument count
static u64 T[MAXN];                     // all terms of size n (Catalan(n-1))
static u64 NN[MAXN], U[MAXN];           // normalising, undecided
static u64 cnt[MAXN][5];                // normalising terms by nf argument count
static u32 best[MAXN][5];               // largest nf leaves by argument count (0 = none)
static int K = 16;

static u32 largest(int n) { u32 b = 0; for (int k = 0; k < 5; k++) b = std::max(b, best[n][k]); return b; }

// contributions that need no contraction: f's nf has fewer than 4 arguments
static void trivialPart(int n) {
    for (int i = 1; i < n; i++) {
        int j = n - i;
        if (!NN[j]) continue;
        for (int t = 0; t < 4; t++) {
            if (!cnt[i][t]) continue;
            cnt[n][t + 1] += cnt[i][t] * NN[j];
            best[n][t + 1] = std::max(best[n][t + 1], (u32)std::min<u64>((u64)best[i][t] + largest(j), SIZE_CAP));
        }
    }
}
static u64 inheritedUndecided(int n) {
    u64 u = 0;
    for (int i = 1; i < n; i++) u += U[i] * T[n - i] + NN[i] * U[n - i];
    return u;
}

// ---------------- sizes <= K: build the tables ---------------------------
static void buildSize(int n, Eval &e, std::vector<u32> &acc) {
    std::vector<u32> touched;
    u64 failed = 0, evaluatedW = 0;
    u64 check[5] = {0, 0, 0, 0, 0};
    if (n == 1) { acc[0] = 1; touched.push_back(0); }
    for (int i = 1; i < n; i++) {
        int j = n - i;
        for (int kf = 0; kf < 5; kf++)
            for (const Cls &f : cls[i][kf])
                for (int ka = 0; ka < 5; ka++)
                    for (const Cls &a : cls[j][ka]) {
                        u64 w = (u64)f.m * a.m;
                        e.maybeReset(); e.begin();
                        u32 r = e.apply(f.id, a.id, 0);
                        if (kf == 4) evaluatedW += w;
                        if (e.fail) { failed += w; continue; }
                        u32 g = e.import(r);
                        if (!acc[g]) touched.push_back(g);
                        if ((u64)acc[g] + w > 0xffffffffull) die("multiplicity overflow");
                        acc[g] += (u32)w;
                        // tally of evaluated results only (cross-checked below)
                        if (kf == 4) {
                            cnt[n][P.nd[g].na] += w;
                            best[n][P.nd[g].na] = std::max(best[n][P.nd[g].na], P.nd[g].sz);
                        }
                    }
    }
    if (n == 1) { cnt[1][0] = 1; best[1][0] = 1; }
    else trivialPart(n);
    size_t per[5] = {0, 0, 0, 0, 0};
    for (u32 g : touched) per[P.nd[g].na]++;
    for (int k = 0; k < 5; k++) cls[n][k].reserve(per[k]);
    u32 big = 0;
    for (u32 g : touched) {
        int k = P.nd[g].na;
        cls[n][k].push_back({g, acc[g]});
        check[k] += acc[g]; acc[g] = 0; big = std::max(big, P.nd[g].sz);
    }
    for (int k = 0; k < 5; k++) if (check[k] != cnt[n][k]) die("table weights disagree with counts");
    if (big != largest(n)) die("largest nf disagrees");
    for (int k = 0; k < 5; k++) NN[n] += cnt[n][k];
    U[n] = inheritedUndecided(n) + failed;
    if (NN[n] + U[n] != T[n]) die("completeness check failed (table)");
    printf("size %2d terms %llu normalising %llu undecided %llu distinct_nf %zu largest_nf %u evaluated %llu nodes %u\n",
           n, (unsigned long long)T[n], (unsigned long long)NN[n], (unsigned long long)U[n],
           touched.size(), largest(n), (unsigned long long)evaluatedW, P.n);
    fflush(stdout);
}

// ---------------- sizes > K: stream without storing ----------------------
struct Frame { int k; u32 a[4]; u64 w; };   // normal form X a0 .. a(k-1)

struct Worker {
    Eval e; int tid = 0; u64 counter = 0; int n = 0;
    u64 failed = 0, seenF = 0, res[5] = {0, 0, 0, 0, 0}; u32 big[5] = {0, 0, 0, 0, 0};
    std::vector<std::string> witnesses;

    u32 node(const Frame &f) {
        u32 t = 0;
        for (int i = 0; i < f.k; i++) t = e.cons(t, f.a[i]);
        return t;
    }
    Frame split(u32 t, u64 w) {
        Frame f; f.k = e.get(t).na; f.w = w;
        for (int i = f.k - 1; i >= 0; i--) { f.a[i] = e.get(t).r; t = e.get(t).l; }
        return f;
    }
    // all normal forms of size-i terms having at least m arguments
    typedef std::function<void(const Frame &)> CB;
    void emit(int i, int m, const CB &cb) {
        if (i <= K) {
            for (int k = m; k < 5; k++)
                for (const Cls &c : cls[i][k]) {
                    if ((counter++ >> 6) % THREADS != (u64)tid) continue;
                    // no caller holds a scratch reference at this point
                    e.maybeReset();
                    cb(split(c.id, c.m));
                }
            return;
        }
        for (int j = 1; j < i; j++) {
            int s = i - j, gm = m ? m - 1 : 0;
            bool possible = false;
            for (int k = gm; k < 5; k++) if (cnt[j][k]) possible = true;
            if (!possible) continue;
            if (s > K) die("argument larger than table");
            emit(j, gm, [&](const Frame &g) {
                u32 mark = e.n;
                for (int ka = 0; ka < 5; ka++) {
                    for (const Cls &a : cls[s][ka]) {
                        if (g.k < 4) {
                            if (g.k + 1 < m) return;
                            Frame f = g; f.a[f.k++] = a.id; f.w = g.w * a.m;
                            cb(f);
                        } else {
                            e.trim(mark); e.begin();
                            u32 r = e.contract(g.a[0], g.a[1], g.a[2], g.a[3], a.id, 0);
                            if (e.fail) continue;     // already counted at size i
                            if (e.get(r).na >= m) cb(split(r, g.w * a.m));
                        }
                    }
                }
                e.release(mark);   // nothing refers to these nodes any more
            });
        }
    }
    void run() {
        e.init();
        for (int i = 5; i < n; i++) {
            int s = n - i;
            if (s > K) die("argument larger than table");
            if (!cnt[i][4]) continue;
            emit(i, 4, [&](const Frame &f) {
                seenF += f.w;
                u32 mark = e.n;
                for (int ka = 0; ka < 5; ka++)
                    for (const Cls &a : cls[s][ka]) {
                        u64 w = f.w * a.m;
                        e.trim(mark); e.begin();
                        u32 r = e.contract(f.a[0], f.a[1], f.a[2], f.a[3], a.id, 0);
                        if (e.fail) {
                            failed += w;
                            if (witnesses.size() < 40) {
                                std::string fs = "X";
                                for (int t = 0; t < 4; t++) {
                                    std::string x = show(e, f.a[t]);
                                    fs += e.get(f.a[t]).na ? " (" + x + ")" : " " + x;
                                }
                                std::string as = show(e, a.id);
                                if (e.get(a.id).na) as = "(" + as + ")";
                                witnesses.push_back("sizes " + std::to_string(i) + "+" + std::to_string(s) + " weight " +
                                    std::to_string(w) + " why " + std::to_string(e.why) + " : " + fs + " " + as);
                            }
                            continue;
                        }
                        const Node &x = e.get(r);
                        res[x.na] += w; big[x.na] = std::max(big[x.na], x.sz);
                    }
                e.release(mark);
            });
        }
    }
};
static void *entry(void *p) { ((Worker *)p)->run(); return nullptr; }

static void streamSize(int n) {
    std::vector<Worker> ws(THREADS);
    pthread_t th[THREADS];
    pthread_attr_t at; pthread_attr_init(&at); pthread_attr_setstacksize(&at, (size_t)256 << 20);
    for (int t = 0; t < THREADS; t++) {
        ws[t].tid = t; ws[t].n = n;
        if (pthread_create(&th[t], &at, entry, &ws[t])) die("thread");
    }
    u64 failed = 0, seenF = 0, want = 0;
    for (int t = 0; t < THREADS; t++) {
        pthread_join(th[t], nullptr);
        Worker &w = ws[t];
        failed += w.failed; seenF += w.seenF;
        for (int k = 0; k < 5; k++) { cnt[n][k] += w.res[k]; best[n][k] = std::max(best[n][k], w.big[k]); }
        for (auto &s : w.witnesses) printf("  UNDECIDED size %d: %s\n", n, s.c_str());
    }
    // the streamed left factors must be exactly those counted at their own size
    for (int i = 5; i < n; i++) want += cnt[i][4];
    if (seenF != want) die("streamed 4-argument weight disagrees with count");
    trivialPart(n);
    for (int k = 0; k < 5; k++) NN[n] += cnt[n][k];
    U[n] = inheritedUndecided(n) + failed;
    if (NN[n] + U[n] != T[n]) die("completeness check failed (stream)");
    printf("size %2d terms %llu normalising %llu undecided %llu largest_nf %u\n", n,
           (unsigned long long)T[n], (unsigned long long)NN[n], (unsigned long long)U[n], largest(n));
    fflush(stdout);
}

// ---------------- --nf mode, used by the plain-rewriter comparison --------
static u32 parse(Eval &e, const std::string &s, size_t &p) {
    u32 t = 0; bool have = false;
    while (p < s.size() && s[p] != ')') {
        if (s[p] == ' ') { p++; continue; }
        u32 x = 0;
        if (s[p] == '(') { p++; x = parse(e, s, p); p++; } else p++;
        t = have ? e.apply(t, x, 0) : x; have = true;
    }
    return t;
}

int main(int argc, char **argv) {
    T[1] = 1;
    for (int n = 2; n < MAXN; n++) for (int i = 1; i < n; i++) T[n] += T[i] * T[n - i];
    if (argc > 1 && !strcmp(argv[1], "--nf")) {
        P.init(16, 8);
        Eval e; e.init();
        std::string line;
        while (std::getline(std::cin, line)) {
            e.reset(); e.begin(); size_t p = 0;
            u32 t = parse(e, line, p);
            puts(e.fail ? "UNDECIDED" : show(e, t).c_str());
        }
        return 0;
    }
    if (argc < 3) die("usage: verify N K");
    int N = atoi(argv[1]); K = atoi(argv[2]);
    if (K > N) K = N;
    if (N >= MAXN || K > 17) die("out of range");
    // every left factor that can contract has >= 5 leaves, so arguments have <= N-5
    if (N - 5 > K) die("K too small for N");
    // 60e6 nodes (960 MB) + 2^27 slots (512 MB): the hard cap on the tables
    P.init(60000000u, 27);
    time_t t0 = time(nullptr);
    {
        Eval e; e.init();
        std::vector<u32> acc(P.cap, 0);
        for (int n = 1; n <= K; n++) { buildSize(n, e, acc); fprintf(stderr, "t=%lds size %d\n", (long)(time(nullptr) - t0), n); }
    }
    for (int n = K + 1; n <= N; n++) { streamSize(n); fprintf(stderr, "t=%lds size %d\n", (long)(time(nullptr) - t0), n); }
    printf("done N=%d K=%d\n", N, K);
    return 0;
}

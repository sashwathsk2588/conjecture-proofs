// S3 exhaustive enumeration by leaf count.   S3:  X x y z w v -> x y (z v) (w v).
// Every term is  f a  (sizes i, n-i);  nf(f a) = apply(nf f, nf a) for normal f, a, where
//   apply(u, b) = u b                        if u has < 4 arguments   (already normal)
//   apply(u, b) = nf( c1 c2 (c3 b) (c4 b) ) if u = X c1 c2 c3 c4, computed as
//                 apply(apply(apply(c1,c2), apply(c3,b)), apply(c4,b)).
// Hash-consed terms (global cons table), memoised apply, in-progress marker => exact loop detection,
// explicit per-pair step budget.  A pair that loops or exceeds the budget is UNDECIDED: no normal form is
// produced for it, and every larger term containing it is counted as "unevaluated" (never dropped silently).
//
// Levels 2..K are STORED (distinct normal forms with multiplicity = number of terms with that nf).
// Levels n > K are processed one at a time by STREAMING (no dedup, weights multiply), so that memory stays
// bounded; whenever nodes or memo run out of room, a compaction keeps only what the stored levels and the
// current recursion still reference.
//
// Usage: s3enum N K BUDGET OUTPREFIX NODES MEMO [MAXSEC]
//   N = largest size, K = largest stored size (K >= N-1 means everything stored and nothing streamed)
//   NODES = hard cap on hash-consed nodes (CT table is 1.25x); MEMO = cap on memo entries (table 1.4x).
//   Memory ~ NODES*(4+4+1+2+5) + MEMO*17 + stored lists (8 bytes per stored normal form).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
#include <functional>
#include <chrono>
#include <pthread.h>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64; typedef uint16_t u16;
static const u32 ERR = 0xFFFFFFFFu, INP = 0xFFFFFFFEu;
enum { E_NONE, E_LOOP, E_BUD, E_MEMO, E_NODES };
static int errkind = E_NONE;

static u32 *L, *R, *CT; static uint8_t *NA; static u16 *SZ;
static u32 nnodes = 1, maxnodes; static u64 ctsz;
struct Slot { u32 u, b, v; };
static Slot* MT; static u64 mtsz, memo_used = 0, memo_cap;
static u64 steps = 0, budget = 0, total_steps = 0;
static inline u64 rng(u64 h, u64 n) { return (u64)(((unsigned __int128)h * n) >> 64); }
static inline u64 h2(u64 a, u64 b) { u64 x = a * 0x9E3779B97F4A7C15ull ^ (b + 0x7F4A7C159E3779B9ull) * 0xC2B2AE3D27D4EB4Full; x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ull; x ^= x >> 32; return x; }
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

static u32 mk(u32 u, u32 b) {
  u64 i = rng(h2(u, b), ctsz);
  while (CT[i]) { u32 n = CT[i]; if (L[n] == u && R[n] == b) return n; if (++i == ctsz) i = 0; }
  if (nnodes >= maxnodes) { errkind = E_NODES; return ERR; }
  u32 n = nnodes++; L[n] = u; R[n] = b; NA[n] = NA[u] + 1;
  u32 s = (u32)SZ[u] + SZ[b]; SZ[n] = s > 65535 ? 65535 : (u16)s; CT[i] = n; return n;
}
static u32 apply(u32 u, u32 b) {
  if (NA[u] < 4) return mk(u, b);
  u64 i = rng(h2(u, b), mtsz);
  while (MT[i].u) { if (MT[i].u == u && MT[i].b == b) break; if (++i == mtsz) i = 0; }
  Slot* s = &MT[i];
  if (s->u) {
    if (s->v == INP) { errkind = E_LOOP; return ERR; }
    if (s->v) return s->v;
  } else {
    if (memo_used >= memo_cap) { errkind = E_MEMO; return ERR; }
    memo_used++; s->u = u; s->b = b; s->v = 0;
  }
  if (++steps > budget) { errkind = E_BUD; return ERR; }
  total_steps++;
  s->v = INP;
  u32 t = L[u], c4 = R[u], c3 = R[t]; t = L[t]; u32 c2 = R[t]; t = L[t]; u32 c1 = R[t];
  u32 r = ERR, a, q;
  do {
    a = apply(c1, c2); if (a == ERR) break;
    q = apply(c3, b);  if (q == ERR) break;
    a = apply(a, q);   if (a == ERR) break;
    q = apply(c4, b);  if (q == ERR) break;
    r = apply(a, q);
  } while (0);
  s = &MT[i];
  s->v = (r == ERR) ? 0 : r;
  return r;
}
static string show(u32 t, size_t cap = 400) {
  if (t == 0) return "X";
  vector<u32> args; u32 n = t; while (n) { args.push_back(R[n]); n = L[n]; }
  string o = "X"; for (size_t k = args.size(); k-- > 0;) { u32 c = args[k]; o += c == 0 ? " X" : " (" + show(c, cap) + ")"; if (o.size() > cap) return o + "...(+)"; } return o;
}

static void init_tables(u64 nodes, u64 memo) {
  maxnodes = (u32)min<u64>(nodes, 0xFFFFFFF0ull); ctsz = (u64)(nodes * 1.25) + 1; memo_cap = memo; mtsz = (u64)(memo * 1.4) + 1;
  L = (u32*)calloc(maxnodes + 1, 4); R = (u32*)calloc(maxnodes + 1, 4); NA = (uint8_t*)calloc(maxnodes + 1, 1); SZ = (u16*)calloc(maxnodes + 1, 2);
  CT = (u32*)calloc(ctsz, 4); MT = (Slot*)calloc(mtsz, sizeof(Slot));
  if (!L || !R || !NA || !SZ || !CT || !MT) { fprintf(stderr, "alloc failed\n"); exit(2); }
  SZ[0] = 1; NA[0] = 0;
}

// ---------- state ----------
typedef vector<u64> List;                  // packed (id << 32) | weight
static vector<List> NF;
static List* EXTRA = nullptr;             // result buffer of a stored level under construction (also a root)
static vector<u32> LIVE;                   // ids held by the running recursion (roots for compaction)
static u64 compactions = 0; static u32 peak_nodes_after = 0;
static void compact() {
  u32 n0 = nnodes; u64 W = (n0 + 63) / 64;
  vector<u64> bits(W + 1, 0); vector<u32> cum(W + 2, 0);
  auto mark = [&](u32 id) { bits[id >> 6] |= 1ull << (id & 63); };
  mark(0);
  for (auto& lv : NF) for (u64 e : lv) mark((u32)(e >> 32));
  for (u32 x : LIVE) if (x != ERR) mark(x);
  if (EXTRA) for (u64 e : *EXTRA) mark((u32)(e >> 32));
  for (u32 n = n0; n-- > 1;) if (bits[n >> 6] >> (n & 63) & 1) { mark(L[n]); mark(R[n]); }
  for (u64 w = 0; w < W; w++) cum[w + 1] = cum[w] + __builtin_popcountll(bits[w]);
  auto rank = [&](u32 id) -> u32 { return cum[id >> 6] + __builtin_popcountll(bits[id >> 6] & ((1ull << (id & 63)) - 1)); };
  u32 nn = cum[W];
  for (u32 n = 1; n < n0; n++) if (bits[n >> 6] >> (n & 63) & 1) { u32 k = rank(n); u32 l = rank(L[n]), r = rank(R[n]); L[k] = l; R[k] = r; NA[k] = NA[n]; SZ[k] = SZ[n]; }
  nnodes = nn;
  for (auto& lv : NF) for (u64& e : lv) e = ((u64)rank((u32)(e >> 32)) << 32) | (e & 0xFFFFFFFFull);
  for (u32& x : LIVE) if (x != ERR) x = rank(x);
  if (EXTRA) for (u64& e : *EXTRA) e = ((u64)rank((u32)(e >> 32)) << 32) | (e & 0xFFFFFFFFull);
  memset(CT, 0, ctsz * 4);
  for (u32 n = 1; n < nnodes; n++) { u64 i = rng(h2(L[n], R[n]), ctsz); while (CT[i]) if (++i == ctsz) i = 0; CT[i] = n; }
  memset(MT, 0, mtsz * sizeof(Slot)); memo_used = 0;
  compactions++; if (nnodes > peak_nodes_after) peak_nodes_after = nnodes;
}
static inline void maybe_compact() { if (nnodes + 4000000 > maxnodes || memo_used + 2000000 > memo_cap) { compact(); if (nnodes + 4000000 > maxnodes || memo_used + 2000000 > memo_cap) { fprintf(stderr, "compaction cannot free enough room (nodes %u memo %llu)\n", nnodes, (unsigned long long)memo_used); exit(3); } } }

// ---------- failure records ----------
struct Fail { int n; int kind; u64 w; string u, b; int i; };
static vector<Fail> fails; static FILE* lg;
static u64 cat(int k) { u64 c = 1; for (int i = 0; i < k; i++) c = c * 2 * (2 * i + 1) / (i + 2); return c; }   // Catalan(k)

// ---------- walking levels ----------
// walk(m, slot, fn): for every (non-deduplicated) element r of level m (normal forms of m-leaf terms that were decided),
// set LIVE[slot] = r and call fn(w) with the number of terms it stands for.  fn must re-read ids from LIVE / NF.
static int K;
static int ONLY = 0;                     // S3_ONLY=n: of the streamed sizes (> K) process only size n
static int RESTRICT = 0;                 // S3_RESTRICT=1: at sizes > K only pairs whose both factors have <= K leaves (a SCAN, not exhaustive)
static int SH_P = 1, SH_I = 0;           // shard i of P: at every both-factors-stored loop in streamed context, keep outer index x with x % P == i
static u64 gpairs = 0, gnorm = 0, gloop = 0, gbud = 0, gother = 0, gpl = 0, gpb = 0;   // counters of the current top-level size
static int top_n = 0;
typedef function<void(u64)> Fn;
static void walk(int m, int slot, const Fn& fn);
// all pairs of sizes (i, m-i), calling fn for each result, with failure bookkeeping iff m == top_n.
static void pairs_at(int m, int slot, const Fn& fn) {
  for (int i = 1; i < m; i++) {
    int j = m - i;
    bool us = i > K, bs = j > K;
    if (RESTRICT && m > K && (us || bs)) continue;
    if (us && bs) { fprintf(stderr, "both factors streamed: N too large for K\n"); exit(4); }
    auto eval = [&](int su, int sb, u64 w) {
      maybe_compact();
      u32 u = LIVE[su], b = LIVE[sb]; steps = 0; errkind = E_NONE; gpairs++;
      u32 r = apply(u, b);
      if (r != ERR) { LIVE[slot] = r; if (m == top_n) gnorm += w; fn(w); }
      else if (m == top_n) {
        if (errkind == E_LOOP) { gloop += w; gpl++; } else if (errkind == E_BUD) { gbud += w; gpb++; } else { gother += w; }
        if (fails.size() < 4000) fails.push_back({m, errkind, w, show(u, 3000), show(b, 3000), i});
      }
    };
    // slots: slot+1 (u), slot+2 (b) when stored; the streamed factor lives in slot+3 (its own recursion uses slot+4..)
    int su = slot + 1, sb = slot + 2;
    if (!us && !bs) {
      for (size_t x = 0; x < NF[i].size(); x++) for (size_t y = 0; y < NF[j].size(); y++) {
        if (m > K && (int)(((((u64)x << 32 | (u64)y) * 0x9E3779B97F4A7C15ull) >> 40) % SH_P) != SH_I) continue;
        LIVE[su] = (u32)(NF[i][x] >> 32); LIVE[sb] = (u32)(NF[j][y] >> 32);
        eval(su, sb, (NF[i][x] & 0xFFFFFFFFull) * (NF[j][y] & 0xFFFFFFFFull));
      }
    } else if (us) {   // u streamed (outer), b stored (inner)
      int ss = slot + 3;
      walk(i, ss, [&](u64 wu) {
        for (size_t y = 0; y < NF[j].size(); y++) { LIVE[sb] = (u32)(NF[j][y] >> 32); eval(ss, sb, wu * (NF[j][y] & 0xFFFFFFFFull)); }
      });
    } else {           // b streamed (outer), u stored (inner)
      int ss = slot + 3;
      walk(j, ss, [&](u64 wb) {
        for (size_t x = 0; x < NF[i].size(); x++) { LIVE[su] = (u32)(NF[i][x] >> 32); eval(su, ss, (NF[i][x] & 0xFFFFFFFFull) * wb); }
      });
    }
  }
}
static void walk(int m, int slot, const Fn& fn) {
  if (m == 1) { LIVE[slot] = 0; fn(1); return; }
  if (m <= K) {
    for (size_t x = 0; x < NF[m].size(); x++) { LIVE[slot] = (u32)(NF[m][x] >> 32); fn(NF[m][x] & 0xFFFFFFFFull); }
    return;
  }
  pairs_at(m, slot, fn);
}

static double t0;
static void* run(void* arg) {
  char** av = (char**)arg;
  int N = atoi(av[1]); K = atoi(av[2]); budget = strtoull(av[3], 0, 10); string out = av[4];
  u64 nodes = strtoull(av[5], 0, 10), memo = strtoull(av[6], 0, 10);
  if (const char* e = getenv("S3_SHARD")) { int a, b2; if (sscanf(e, "%d/%d", &a, &b2) == 2 && b2 >= 1 && a >= 0 && a < b2) { SH_I = a; SH_P = b2; } }
  if (getenv("S3_RESTRICT")) RESTRICT = 1;
  if (getenv("S3_ONLY")) ONLY = atoi(getenv("S3_ONLY"));
  init_tables(nodes, memo); NF.resize(N + 2); LIVE.assign(3 * (N + 6), ERR);
  NF[1].push_back((0ull << 32) | 1);
  lg = fopen((out + "_over.log").c_str(), "w");
  t0 = now();
  printf("size  1: terms 1\n");
  for (int n = 2; n <= N; n++) {
    if (n > K && ONLY && n != ONLY) continue;
    gpairs = gnorm = gloop = gbud = gother = gpl = gpb = 0; top_n = n; fails.clear();
    if (n <= K) {
      List buf; buf.reserve(1 << 20);
      auto sink = [&](u64 w) { if (w >= (1ull << 32)) { fprintf(stderr, "weight overflow\n"); exit(5); } buf.push_back(((u64)LIVE[0] << 32) | w); };
      LIVE[0] = ERR; EXTRA = &buf;
      pairs_at(n, 0, sink);
      EXTRA = nullptr;
      sort(buf.begin(), buf.end());
      List cur; cur.reserve(buf.size());
      for (u64 e : buf) { if (!cur.empty() && (cur.back() >> 32) == (e >> 32)) cur.back() += (e & 0xFFFFFFFFull); else cur.push_back(e); }
      { List().swap(buf); }
      u32 maxsz = 0; u64 normw = 0; for (u64 e : cur) { normw += e & 0xFFFFFFFFull; u32 s = SZ[(u32)(e >> 32)]; if (s > maxsz) maxsz = s; }
      NF[n] = std::move(cur); NF[n].shrink_to_fit();
      compact();
      u64 total = cat(n - 1);
      printf("size %2d: terms %llu normalise %llu loop %llu over_budget %llu other %llu unevaluated %llu | pairs %llu distinct_nf %zu largest_nf %u | fail-pairs loop %llu bud %llu | nodes %u memo_steps %llu %.1fs\n",
        n, (unsigned long long)total, (unsigned long long)gnorm, (unsigned long long)gloop, (unsigned long long)gbud, (unsigned long long)gother,
        (unsigned long long)(total - gnorm - gloop - gbud - gother), (unsigned long long)gpairs, NF[n].size(), maxsz, (unsigned long long)gpl, (unsigned long long)gpb, nnodes, (unsigned long long)total_steps, now() - t0);
    } else {
      // streaming: count only
      LIVE[0] = ERR; u64 cnt = 0; u32 maxsz = 0;
      pairs_at(n, 0, [&](u64 w) { cnt += w; u32 s = SZ[LIVE[0]]; if (s > maxsz) maxsz = s; });
      u64 total = cat(n - 1);
      printf("RAW%s shard %d/%d n=%d norm=%llu loop=%llu bud=%llu other=%llu evalpairs=%llu failpairs_loop=%llu failpairs_bud=%llu\n", RESTRICT ? "-RESTRICTED-SCAN" : "", SH_I, SH_P, n, (unsigned long long)gnorm, (unsigned long long)gloop, (unsigned long long)gbud, (unsigned long long)gother, (unsigned long long)gpairs, (unsigned long long)gpl, (unsigned long long)gpb);
      printf("size %2d: terms %llu normalise %llu loop %llu over_budget %llu other %llu unevaluated %llu | evaluated_pairs %llu largest_nf %u | fail-pairs loop %llu bud %llu | compactions %llu nodes_peak_after %u memo_steps %llu %.1fs\n",
        n, (unsigned long long)total, (unsigned long long)gnorm, (unsigned long long)gloop, (unsigned long long)gbud, (unsigned long long)gother,
        (unsigned long long)(total - gnorm - gloop - gbud - gother), (unsigned long long)gpairs, maxsz, (unsigned long long)gpl, (unsigned long long)gpb, (unsigned long long)compactions, peak_nodes_after, (unsigned long long)total_steps, now() - t0);
    }
    for (auto& f : fails) fprintf(lg, "n=%d kind=%s weight=%llu i=%d u=%s | b=%s\n", f.n, f.kind == E_LOOP ? "LOOP" : f.kind == E_BUD ? "BUDGET" : "OTHER", (unsigned long long)f.w, f.i, f.u.c_str(), f.b.c_str());
    fflush(lg); fflush(stdout);
  }
  fclose(lg); return 0;
}

// ---------- eval of one source term (mode: s3enum eval "TERM" BUDGET NODES MEMO) ----------
static const char* ps;
struct T { int l = -1, r = -1; }; static vector<T> tree;
static int parse_atom();
static int parse_term() { int t = parse_atom(); while (*ps == 'X' || *ps == '(') { int a = parse_atom(); tree.push_back({t, a}); t = tree.size() - 1; } return t; }
static int parse_atom() {
  if (*ps == 'X') { ps++; tree.push_back({-1, -1}); return tree.size() - 1; }
  if (*ps == '(') { ps++; int t = parse_term(); if (*ps != ')') { fprintf(stderr, "parse error\n"); exit(2); } ps++; return t; }
  fprintf(stderr, "parse error at '%s'\n", ps); exit(2);
}
static u32 nf_tree(int t) {
  if (tree[t].l < 0) return 0;
  u32 f = nf_tree(tree[t].l); if (f == ERR) return ERR; u32 a = nf_tree(tree[t].r); if (a == ERR) return ERR;
  return apply(f, a);
}
static void* run_eval(void* arg) {
  char** av = (char**)arg; budget = strtoull(av[3], 0, 10); init_tables(strtoull(av[4], 0, 10), strtoull(av[5], 0, 10));
  string s; for (char* c = av[2]; *c; c++) if (*c != ' ') s += *c; ps = s.c_str(); int root = parse_term();
  steps = 0; errkind = E_NONE; u32 r = nf_tree(root);
  size_t leaves = 0; for (char c : s) if (c == 'X') leaves++;
  if (r != ERR) printf("term %s (%zu leaves): NORMALISES, normal form has %u leaves, steps %llu\nnf: %s\n", s.c_str(), leaves, (unsigned)SZ[r], (unsigned long long)steps, show(r, 100000).c_str());
  else printf("term %s (%zu leaves): %s after %llu steps (budget %llu)\n", s.c_str(), leaves, errkind == E_LOOP ? "LOOP (genuine divergence: apply re-entered itself)" : errkind == E_BUD ? "OVER BUDGET (undecided; not a proof of divergence)" : "TABLE LIMIT", (unsigned long long)steps, (unsigned long long)budget);
  return 0;
}
int main(int argc, char** argv) {
  if (argc >= 6 && !strcmp(argv[1], "eval")) { pthread_attr_t a2; pthread_attr_init(&a2); pthread_attr_setstacksize(&a2, (size_t)1 << 30); pthread_t t2; pthread_create(&t2, &a2, run_eval, argv); pthread_join(t2, 0); return 0; }
  if (argc < 7) { fprintf(stderr, "usage: s3enum N K BUDGET OUTPREFIX NODES MEMO\n"); return 1; }
  pthread_attr_t at; pthread_attr_init(&at); pthread_attr_setstacksize(&at, (size_t)1 << 30);
  pthread_t th; if (pthread_create(&th, &at, run, argv)) { fprintf(stderr, "thread create failed\n"); return 2; }
  pthread_join(th, 0); return 0;
}

// S4 evaluator: X x y z w v -> z (x w v) (y w v).  Hash-consed terms, memoised apply, loop detection.
// Modes:
//   s4 enum N BUDGET [out_prefix] [NODES_LOG2 MEMO_LOG2]   exhaustive enumeration by leaf count
//   s4 eval "TERM" BUDGET [MAXSEC] [NODES_LOG2 MEMO_LOG2]  evaluate one source term, e.g. "X(XX)X"
// BUDGET = max number of memo-miss apply calls ("steps") per top-level pair (enum) / per whole eval (eval).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <chrono>
#include <pthread.h>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64;
static const u32 ERR = 0xFFFFFFFFu, INP = 0xFFFFFFFEu;
enum { E_NONE, E_LOOP, E_BUD, E_NODES, E_MEMO, E_TIME };
static int errkind = E_NONE;

static u32 *L, *R, *CT; static uint8_t *NA; static u64 *SZ;   // node arrays
static u32 nnodes = 1, maxnodes; static u64 ctsz; static bool useSZ = true;
static inline u64 rng(u64 h, u64 n) { return (u64)(((unsigned __int128)h * n) >> 64); }
struct Slot { u32 u, b, v; };
static Slot* MT; static u64 mtsz, memo_used = 0, memo_cap;
static u64 steps = 0, budget = 0, total_steps = 0; static double deadline = 1e300;
static vector<pair<u32,u32>> cstack;                          // in-progress calls
static vector<pair<u32,u32>> loop_chain, err_stack; static size_t maxdepth = 0;
static inline void snap() { if (err_stack.empty()) err_stack = cstack; }                      // cycle found

static inline u64 h2(u64 a, u64 b) { u64 x = a * 0x9E3779B97F4A7C15ull ^ (b + 0x7F4A7C159E3779B9ull) * 0xC2B2AE3D27D4EB4Full; x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ull; x ^= x >> 32; return x; }
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

static u32 mk(u32 u, u32 b) {
  u64 i = rng(h2(u, b), ctsz);
  while (CT[i]) { u32 n = CT[i]; if (L[n] == u && R[n] == b) return n; if (++i == ctsz) i = 0; }
  if (nnodes >= maxnodes) { errkind = E_NODES; snap(); return ERR; }
  u32 n = nnodes++; L[n] = u; R[n] = b; NA[n] = NA[u] + 1;
  if (useSZ) { u64 s = SZ[u] + SZ[b]; SZ[n] = s < (1ull << 62) ? s : (1ull << 62); } CT[i] = n; return n;
}
static u32 apply(u32 u, u32 b) {
  if (NA[u] < 4) return mk(u, b);
  u64 i = rng(h2(u, b), mtsz);
  while (MT[i].u) { if (MT[i].u == u && MT[i].b == b) break; if (++i == mtsz) i = 0; }
  Slot* s = &MT[i];
  if (s->u) {
    if (s->v == INP) {  // loop
      size_t k = cstack.size(); while (k > 0 && !(cstack[k-1].first == u && cstack[k-1].second == b)) k--;
      loop_chain.assign(cstack.begin() + (k ? k - 1 : 0), cstack.end());
      errkind = E_LOOP; return ERR;
    }
    if (s->v) return s->v;
  } else {
    if (memo_used >= memo_cap) { errkind = E_MEMO; snap(); return ERR; }
    memo_used++; s->u = u; s->b = b; s->v = 0;
  }
  if (++steps > budget) { errkind = E_BUD; snap(); return ERR; }
  total_steps++;
  if ((total_steps & 0xFFFFF) == 0 && now() > deadline) { errkind = E_TIME; snap(); return ERR; }
  s->v = INP; cstack.push_back({u, b}); if (cstack.size() > maxdepth) maxdepth = cstack.size();
  u32 t = L[u], c4 = R[u], c3 = R[t]; t = L[t]; u32 c2 = R[t]; t = L[t]; u32 c1 = R[t];
  u32 r = ERR, a, q;
  do {
    a = apply(c1, c4); if (a == ERR) break;
    a = apply(a, b);   if (a == ERR) break;
    a = apply(c3, a);  if (a == ERR) break;
    q = apply(c2, c4); if (q == ERR) break;
    q = apply(q, b);   if (q == ERR) break;
    r = apply(a, q);
  } while (0);
  cstack.pop_back();
  s = &MT[i];  // table never moves
  s->v = (r == ERR) ? 0 : r;
  return r;
}

static string show(u32 t) { if (t == 0) return "X"; string a = show(L[t]); u32 r = R[t]; return a + (r == 0 ? "X" : "(" + show(r) + ")"); }
static u64 dag_cap = ~0ull;
static u64 dag_size(u32 root) {  // distinct nodes (incl. X) reachable (stops counting past dag_cap)
  unordered_set<u32> seen; vector<u32> st{root}; while (!st.empty()) { if (seen.size() > dag_cap) return seen.size(); u32 n = st.back(); st.pop_back(); if (!seen.insert(n).second) continue; if (n) { st.push_back(L[n]); st.push_back(R[n]); } } return seen.size();
}
#include <map>
#include <cmath>
#include <algorithm>
static string tree_size(u32 root) {   // exact tree leaf count as decimal string (bignum add via __int128 saturating is not enough; use long double + exact u128)
  unordered_map<u32, unsigned __int128> m; vector<pair<u32,bool>> st{{root,false}};
  while (!st.empty()) { auto [n, d] = st.back(); st.pop_back(); if (m.count(n)) continue; if (n == 0) { m[0] = 1; continue; }
    if (!d) { st.push_back({n,true}); st.push_back({L[n],false}); st.push_back({R[n],false}); } else m[n] = m[L[n]] + m[R[n]]; }
  unsigned __int128 v = m[root]; string s; if (!v) return "0"; while (v) { s += char('0' + (int)(v % 10)); v /= 10; } return string(s.rbegin(), s.rend());
}
static double lg2size(u32 root) {   // log2 of tree leaf count (double)
  unordered_map<u32, double> m; vector<pair<u32,bool>> st{{root,false}};
  while (!st.empty()) { auto [n, d] = st.back(); st.pop_back(); if (m.count(n)) continue; if (n == 0) { m[0] = 0; continue; }
    if (!d) { st.push_back({n,true}); st.push_back({L[n],false}); st.push_back({R[n],false}); } else { double a = m[L[n]], c = m[R[n]]; double hi = max(a,c), lo = min(a,c); m[n] = hi + log2(1 + exp2(lo - hi)); } }
  return m[root];
}
static void dump_dag(u32 root) {   // normal form X c1..ck: print each distinct argument-level subterm as  id: X c1 .. ck
  unordered_map<u32,int> id; vector<u32> order; vector<pair<u32,bool>> st{{root,false}};
  auto args = [&](u32 n){ vector<u32> a; while (n) { a.push_back(R[n]); n = L[n]; } reverse(a.begin(), a.end()); return a; };
  while (!st.empty()) { auto [n, d] = st.back(); st.pop_back(); if (n == 0 || id.count(n)) continue;
    if (!d) { st.push_back({n,true}); for (u32 c : args(n)) st.push_back({c,false}); } else { id[n] = order.size(); order.push_back(n); } }
  for (u32 n : order) { printf("    n%d = X", id[n]); for (u32 c : args(n)) { if (c == 0) printf(" X"); else printf(" n%d", id[c]); } printf("\n"); }
  printf("    root = n%d\n", id[root]);
}
static void init_tables(u64 nodesM, u64 memoM) {   // sizes in millions (fractions via x/1000 if < 1000: values are in thousands when given as 'k')
  u64 nn = nodesM, mm = memoM;
  maxnodes = (u32)min<u64>(nn, 0xFFFFFFF0ull);
  ctsz = (u64)(nn * 1.25) + 1; memo_cap = mm; mtsz = (u64)(mm * 1.4) + 1;
  L = (u32*)calloc(maxnodes + 1, 4); R = (u32*)calloc(maxnodes + 1, 4); NA = (uint8_t*)calloc(maxnodes + 1, 1); SZ = useSZ ? (u64*)calloc(maxnodes + 1, 8) : (u64*)calloc(1, 8);
  CT = (u32*)calloc(ctsz, 4); MT = (Slot*)calloc(mtsz, sizeof(Slot));
  if (!L || !R || !NA || !SZ || !CT || !MT) { fprintf(stderr, "alloc failed\n"); exit(2); }
  SZ[0] = 1; NA[0] = 0;
}
static const char* ekname(int e) { return e == E_LOOP ? "LOOP" : e == E_BUD ? "BUDGET" : e == E_NODES ? "NODES" : e == E_MEMO ? "MEMO" : e == E_TIME ? "TIME" : "none"; }

// ---------- enumeration ----------
struct Ent { u32 nf; u32 i, ju, jb; u64 mult; };
struct Args { int mode; int N; u64 budget; string out, term; double maxsec; u64 nodes, memo; };
static Args A;
static void* run_enum(void*) {
  init_tables(A.nodes, A.memo);
  vector<vector<Ent>> NF(A.N + 1); NF[1].push_back({0, 0, 0, 0, 1});
  FILE* lg = fopen((A.out + "_over.log").c_str(), "w");
  double t0 = now(); budget = A.budget;
  for (int n = 2; n <= A.N; n++) {
    unordered_map<u32, u32> idx; u64 pairs = 0, nloop = 0, nbud = 0, nother = 0, wn = 0, wl = 0, wb = 0, wo = 0; u64 maxsz = 0; u32 maxnf = 0;
    vector<Ent> cur;
    for (int i = 1; i < n; i++) for (u32 ju = 0; ju < NF[i].size(); ju++) for (u32 jb = 0; jb < NF[n - i].size(); jb++) {
      Ent &eu = NF[i][ju], &eb = NF[n - i][jb]; u64 w = eu.mult * eb.mult; pairs++; steps = 0; errkind = E_NONE; cstack.clear();
      u32 r = apply(eu.nf, eb.nf);
      if (r != ERR) {
        wn += w; auto it = idx.find(r);
        if (it == idx.end()) { idx[r] = cur.size(); cur.push_back({r, (u32)i, ju, jb, w}); if (SZ[r] > maxsz) { maxsz = SZ[r]; maxnf = r; } } else cur[it->second].mult += w;
      } else {
        // source term text
        string src;
        { // reconstruct witnesses
          struct F { static string wit(vector<vector<Ent>>& NF, int n, u32 j) { Ent& e = NF[n][j]; if (n == 1) return "X"; return "(" + wit(NF, e.i, e.ju) + " " + wit(NF, n - e.i, e.jb) + ")"; } };
          src = "(" + F::wit(NF, i, ju) + " " + F::wit(NF, n - i, jb) + ")";
        }
        if (errkind == E_LOOP) { nloop++; wl += w; } else if (errkind == E_BUD) { nbud++; wb += w; } else { nother++; wo += w; }
        fprintf(lg, "n=%d kind=%s weight=%llu u=%s b=%s src=%s\n", n, ekname(errkind), (unsigned long long)w, show(eu.nf).c_str(), show(eb.nf).c_str(), src.c_str());
        if (errkind == E_LOOP) { fprintf(lg, "  chain:"); for (auto& c : loop_chain) fprintf(lg, " [%s | %s]", show(c.first).c_str(), show(c.second).c_str()); fprintf(lg, "\n"); }
        fflush(lg);
      }
    }
    NF[n] = cur;
    printf("size %2d: pairs %llu distinct_nf %zu largest_nf_leaves %llu | terms normalising %llu loop %llu over_budget %llu other %llu | pairs loop %llu bud %llu other %llu | nodes %u memo %llu %.1fs\n",
      n, (unsigned long long)pairs, cur.size(), (unsigned long long)maxsz, (unsigned long long)wn, (unsigned long long)wl, (unsigned long long)wb, (unsigned long long)wo,
      (unsigned long long)nloop, (unsigned long long)nbud, (unsigned long long)nother, nnodes, (unsigned long long)memo_used, now() - t0);
    fflush(stdout);
    if (cur.empty() && n > 2) break;
  }
  fclose(lg); return 0;
}
// ---------- eval of a source term ----------
static const char* ps; static u32 perr;
static int sz_leaves = 0;
// parser into node ids is not directly usable (source terms are unevaluated): build tree explicitly
struct T { int l = -1, r = -1; }; static vector<T> tree;
static int parse_atom();
static int parse_term() { int t = parse_atom(); while (*ps == 'X' || *ps == '(') { int a = parse_atom(); tree.push_back({t, a}); t = tree.size() - 1; } return t; }
static int parse_atom() {
  while (*ps == ' ') ps++;
  if (*ps == 'X') { ps++; tree.push_back({-1, -1}); return tree.size() - 1; }
  if (*ps == '(') { ps++; int t = parse_term(); while (*ps == ' ') ps++; if (*ps != ')') { fprintf(stderr, "parse error\n"); exit(2); } ps++; return t; }
  fprintf(stderr, "parse error at '%s'\n", ps); exit(2);
}
static int tree_leaves(int t) { return tree[t].l < 0 ? 1 : tree_leaves(tree[t].l) + tree_leaves(tree[t].r); }
static u32 nf_tree(int t) {
  if (tree[t].l < 0) return 0;
  u32 f = nf_tree(tree[t].l); if (f == ERR) return ERR; u32 a = nf_tree(tree[t].r); if (a == ERR) return ERR; u32 r = apply(f, a);
  if (getenv("S4_VERBOSE")) { if (r == ERR) printf("  [subterm] -> %s (steps %llu nodes %u)\n", ekname(errkind), (unsigned long long)steps, nnodes); else if (tree_leaves(t) >= 3) { printf("  [subterm leaves %d] steps %llu nodes %u nf: tree %s dag %llu spine %d\n", tree_leaves(t), (unsigned long long)steps, nnodes, tree_size(r).c_str(), (unsigned long long)dag_size(r), (int)NA[r]); if (getenv("S4_DUMP") && dag_size(r) < 100) dump_dag(r); } }
  return r;
}
static void* run_eval(void*) {
  useSZ = false; init_tables(A.nodes, A.memo); budget = A.budget; steps = 0; deadline = now() + A.maxsec;
  string s; for (char c : A.term) if (c != ' ') s += c; ps = s.c_str(); int root = parse_term();
  double t0 = now(); u32 r = nf_tree(root);
  printf("term: %s\nleaves: %zu\n", s.c_str(), (size_t)count(s.begin(), s.end(), 'X'));
  if (r != ERR) {
    printf("outcome: NORMALISES\nsteps (memo-miss apply calls): %llu\nnormal form: tree leaves %s, DAG nodes %llu, spine length %d\n", (unsigned long long)steps, tree_size(r).c_str(), (unsigned long long)dag_size(r), (int)NA[r]);
    if (dag_size(r) < 40) printf("nf: %s\n", show(r).c_str());
  } else {
    printf("outcome: %s\nsteps: %llu, nodes %u, memo entries %llu\n", errkind == E_LOOP ? "LOOP" : "UNDECIDED", (unsigned long long)steps, nnodes, (unsigned long long)memo_used);
    if (errkind != E_LOOP) { printf("undecided reason: %s limit\nmax recursion depth reached: %zu; depth at abort: %zu\n", ekname(errkind), maxdepth, err_stack.size());
      size_t D = err_stack.size(); size_t stepk = D / 12 + 1; dag_cap = 3000000;
      if (getenv("S4_SERIES")) { size_t M = atoi(getenv("S4_SERIES")); FILE* f = fopen("stack_series.tsv", "w"); fprintf(f, "depth\tdag_u\tlog2_leaves_u\tdag_b\tspine_u\tspine_b\n"); for (size_t j = 0; j < M && D; j++) { size_t k = (size_t)((double)j * D / M); auto& c = err_stack[k]; fprintf(f, "%zu\t%llu\t%.1f\t%llu\t%d\t%d\n", k, (unsigned long long)dag_size(c.first), lg2size(c.first), (unsigned long long)dag_size(c.second), (int)NA[c.first], (int)NA[c.second]); } fclose(f); }
      printf("in-progress stack at abort (depth: leaves(u) dagnodes(u) spine(u) | leaves(b) dag(b) spine(b)):\n");
      for (size_t k = 0; k < D; k += stepk) { auto& c = err_stack[k]; if (dag_size(c.first) > dag_cap) { printf("  %zu: dag > %llu nodes (skipped)\n", k, (unsigned long long)dag_cap); continue; }
        printf("  %zu: 2^%.1f %llu %d | 2^%.1f %llu %d\n", k, lg2size(c.first), (unsigned long long)dag_size(c.first), (int)NA[c.first], lg2size(c.second), (unsigned long long)dag_size(c.second), (int)NA[c.second]); } }
    else { printf("loop chain (%zu calls), each [u | b]:\n", loop_chain.size()); for (auto& c : loop_chain) printf("  %s | %s\n", show(c.first).c_str(), show(c.second).c_str()); }
  }
  printf("nodes %u memo %llu time %.1fs\n", nnodes, (unsigned long long)memo_used, now() - t0);
  return 0;
}
int main(int argc, char** argv) {
  if (argc < 4) { fprintf(stderr, "usage: s4 enum N BUDGET [out] [NODES MEMO_ENTRIES]  (absolute counts) | s4 eval TERM BUDGET [maxsec] [NODES MEMO_ENTRIES]  (absolute counts)\n"); return 1; }
  A.nodes = 40000000; A.memo = 12000000; A.maxsec = 1e9;
  if (!strcmp(argv[1], "enum")) { A.mode = 0; A.N = atoi(argv[2]); A.budget = strtoull(argv[3], 0, 10); A.out = argc > 4 ? argv[4] : "enum"; if (argc > 6) { A.nodes = strtoull(argv[5], 0, 10); A.memo = strtoull(argv[6], 0, 10); } }
  else { A.mode = 1; A.term = argv[2]; A.budget = strtoull(argv[3], 0, 10); if (argc > 4) A.maxsec = atof(argv[4]); if (argc > 6) { A.nodes = strtoull(argv[5], 0, 10); A.memo = strtoull(argv[6], 0, 10); } }
  pthread_attr_t at; pthread_attr_init(&at); pthread_attr_setstacksize(&at, (size_t)8 << 30);
  pthread_t th; if (pthread_create(&th, &at, A.mode ? run_eval : run_enum, 0)) { fprintf(stderr, "thread create failed\n"); return 2; }
  pthread_join(th, 0); return 0;
}

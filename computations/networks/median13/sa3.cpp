// Second local search for median networks: incremental evaluation, more move
// types, and optional adaptive weights on failing inputs.
// Build: clang++ -O3 -march=native -o sa3 sa3.cpp
// Usage: ./sa3 n m seed seconds weighted(0|1) [netfile|-]
//  netfile: a line "NET ... : (i,j) (i,j) ..." or a plain list of pairs; if it
//  holds more than m comparators, random ones are removed at each restart.
// Cost = (weighted) number of failing inputs among weights h-1 and h, h=(n+1)/2.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef uint64_t u64;
typedef pair<int,int> P;
static int n, m, W;
static u64 cache_[72][16][64];   // cache_[s][c] = channel c before step s
static u64 scratch[72][2][64];
static u64 X[16][64], WANT[64], MASK[64];
static double wt[4096];

static inline bool same(const u64* a, const u64* b) {
  u64 d = 0; for (int w = 0; w < W; w++) d |= a[w] ^ b[w]; return d == 0;
}
static void rebuild(const vector<P>& net, int from) {
  for (int s = from; s < m; s++) {
    memcpy(cache_[s + 1], cache_[s], sizeof(u64) * 64 * n);
    u64 *a = cache_[s + 1][net[s].first], *b = cache_[s + 1][net[s].second];
    for (int w = 0; w < W; w++) { u64 lo = a[w] & b[w], hi = a[w] | b[w]; a[w] = lo; b[w] = hi; }
  }
}
static double score(const u64* v, int& nfail) {
  double s = 0; nfail = 0;
  for (int w = 0; w < W; w++) {
    u64 d = (v[w] ^ WANT[w]) & MASK[w];
    nfail += __builtin_popcountll(d);
    while (d) { s += wt[w * 64 + __builtin_ctzll(d)]; d &= d - 1; }
  }
  return s;
}
// output channel of the candidate net, reusing the cache of the current net
static const u64* eval(const vector<P>& old, const vector<P>& nw, int out) {
  int k = 0; while (k < m && old[k] == nw[k]) k++;
  int last = m - 1; while (last >= k && old[last] == nw[last]) last--;
  const u64* ptr[16]; bool dirty[16] = {false}; int nd = 0;
  for (int c = 0; c < n; c++) ptr[c] = cache_[k][c];
  auto setd = [&](int c, bool d) { nd += (int)d - (int)dirty[c]; dirty[c] = d; };
  for (int s = k; s < m; s++) {
    if (nd == 0 && s > last) return cache_[m][out];
    int i = nw[s].first, j = nw[s].second, a = old[s].first, b = old[s].second;
    if (nw[s] == old[s] && !dirty[i] && !dirty[j]) {
      ptr[i] = cache_[s + 1][i]; ptr[j] = cache_[s + 1][j];
    } else {
      const u64 *x = ptr[i], *y = ptr[j];
      u64 *lo = scratch[s][0], *hi = scratch[s][1];
      for (int w = 0; w < W; w++) { lo[w] = x[w] & y[w]; hi[w] = x[w] | y[w]; }
      ptr[i] = lo; ptr[j] = hi;
      setd(i, !same(lo, cache_[s + 1][i])); setd(j, !same(hi, cache_[s + 1][j]));
      if (!dirty[i]) ptr[i] = cache_[s + 1][i];
      if (!dirty[j]) ptr[j] = cache_[s + 1][j];
      for (int c : {a, b}) if (c != i && c != j) {
        setd(c, !same(ptr[c], cache_[s + 1][c]));
        if (!dirty[c]) ptr[c] = cache_[s + 1][c];
      }
    }
  }
  return dirty[out] ? ptr[out] : cache_[m][out];
}

int main(int argc, char** argv) {
  n = atoi(argv[1]); m = atoi(argv[2]);
  unsigned seed = atoi(argv[3]); double secs = atof(argv[4]); int weighted = atoi(argv[5]);
  string init = argc > 6 ? argv[6] : "-";
  mt19937_64 rng(seed);
  int h = (n + 1) / 2, N = 0;
  for (int x = 0; x < (1 << n); x++) {
    int pc = __builtin_popcount(x);
    if (pc != h - 1 && pc != h) continue;
    for (int c = 0; c < n; c++) if ((x >> c) & 1) X[c][N / 64] |= 1ULL << (N % 64);
    if (pc == h) WANT[N / 64] |= 1ULL << (N % 64);
    MASK[N / 64] |= 1ULL << (N % 64);
    N++;
  }
  W = (N + 63) / 64;
  vector<P> initc;
  if (init != "-") {
    FILE* f = fopen(init.c_str(), "r"); if (!f) { perror("netfile"); return 2; }
    static char line[8192];
    while (fgets(line, sizeof line, f)) {
      if (line[0] == '#') continue;
      for (char* p = line; (p = strchr(p, '(')); p++) { int a, b; if (sscanf(p, "(%d,%d)", &a, &b) == 2) initc.push_back({a, b}); }
    }
    fclose(f);
  }
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  auto U = [&] { return (double)(rng() >> 11) / 9007199254740992.0; };
  auto rpair = [&] { int i = rng() % n, j = rng() % (n - 1); if (j >= i) j++; if (i > j) swap(i, j); return P(i, j); };
  memcpy(cache_[0], X, sizeof(X));
  int best = 1 << 30, restarts = 0; long long iters = 0;
  double runtime = weighted ? 240.0 : 90.0;
  while (el() < secs) {
    vector<P> cur; int out = (n - 1) / 2;
    if (!initc.empty()) { cur = initc; while ((int)cur.size() > m) cur.erase(cur.begin() + rng() % cur.size()); while ((int)cur.size() < m) cur.push_back(rpair()); }
    else for (int k = 0; k < m; k++) cur.push_back(rpair());
    for (int b = 0; b < N; b++) wt[b] = 1;
    rebuild(cur, 0);
    int nf; double cc = score(cache_[m][out], nf);
    double rs = el(); double T = 2.0; long long it = 0;
    vector<P> nx = cur;
    bool done = false;
    while (!done) {
      if ((it & 1023) == 0) {
        double fr = (el() - rs) / runtime; if (fr >= 1 || el() >= secs) break;
        if (!weighted) T = 2.0 * pow(0.15, fr);
        else T = (fr < 0.25) ? 2.5 * pow(0.3, fr * 4) : 0.75;
      }
      if (weighted && (it % 20000) == 19999 && el() - rs > runtime * 0.25) {
        const u64* v = cache_[m][out];
        for (int w = 0; w < W; w++) { u64 d = (v[w] ^ WANT[w]) & MASK[w]; while (d) { wt[w * 64 + __builtin_ctzll(d)] += 0.25; d &= d - 1; } }
        for (int b = 0; b < N; b++) wt[b] = 1 + (wt[b] - 1) * 0.98;
        cc = score(v, nf);
      }
      it++;
      nx = cur; int nout = out; int mv = rng() % 100;
      int k = rng() % m;
      if (mv < 40) nx[k] = rpair();
      else if (mv < 62) { if (rng() & 1) { int x = rng() % nx[k].second; nx[k].first = x; } else nx[k].second = nx[k].first + 1 + rng() % (n - 1 - nx[k].first); }
      else if (mv < 74) { int a = rng() % (m - 1); swap(nx[a], nx[a + 1]); }
      else if (mv < 88) { int l = rng() % m; P p = (mv < 81) ? rpair() : nx[k]; nx.erase(nx.begin() + k); nx.insert(nx.begin() + l, p); }
      else if (mv < 99) {  // exchange two channel names on a window of comparators
        int a = rng() % n, b = rng() % (n - 1); if (b >= a) b++;
        int e = (rng() & 1) ? m : min(m, k + 1 + (int)(rng() % 8));
        for (int s = k; s < e; s++) {
          int &x = nx[s].first, &y = nx[s].second;
          if (x == a) x = b; else if (x == b) x = a;
          if (y == a) y = b; else if (y == b) y = a;
          if (x > y) swap(x, y);
        }
      } else nout = rng() % n;
      if (nx == cur && nout == out) continue;
      int nnf; const u64* v = eval(cur, nx, nout); double nc = score(v, nnf);
      if (nc <= cc || U() < exp((cc - nc) / T)) {
        int from = 0; while (from < m && cur[from] == nx[from]) from++;
        cur = nx; out = nout; cc = nc; nf = nnf; rebuild(cur, from);
        if (nf < best) {
          best = nf; printf("[%.0fs] seed=%u restart=%d best_fail=%d\n", el(), seed, restarts, best);
          if (best <= 10) { printf("NET n=%d m=%d out=%d fail=%d:", n, m, out, nf); for (auto& p : cur) printf(" (%d,%d)", p.first, p.second); printf("\n"); }
          fflush(stdout);
          if (best == 0) { printf("FOUND\n"); return 0; }
        }
      }
    }
    iters += it; restarts++;
  }
  printf("END seed=%u n=%d m=%d weighted=%d best_fail=%d restarts=%d iters=%lld\n", seed, n, m, weighted, best, restarts, iters);
}

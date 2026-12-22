// Simulated annealing for median networks (fixed output channel).
// Build: clang++ -O3 -march=native -o sa sa.cpp
// Usage: ./sa n m seed seconds [initfile|-] [T0] [T1]
//  n odd; m = number of comparators; cost = #failing inputs among the
//  C(n,h-1) inputs with h-1 ones (want 0) and C(n,h) with h ones (want 1), h=(n+1)/2.
// initfile: "n=.. out=.." header then comparators "(i,j)" -- if it has more than m
//  comparators, the extra count is removed at random (one removal per restart).
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>
#include <random>
using namespace std;
typedef uint64_t u64;
static int n, m, W;
static u64 X[16][64];       // channel c, word w: input bits
static u64 WANT[64], MASK[64];
struct Net { vector<pair<int,int>> c; int out; };

static int cost(const Net& N) {
  static u64 v[16][64];
  memcpy(v, X, sizeof(X));
  for (auto& p : N.c) {
    u64 *a = v[p.first], *b = v[p.second];
    for (int w = 0; w < W; w++) { u64 lo = a[w] & b[w], hi = a[w] | b[w]; a[w] = lo; b[w] = hi; }
  }
  int bad = 0;
  for (int w = 0; w < W; w++) bad += __builtin_popcountll((v[N.out][w] ^ WANT[w]) & MASK[w]);
  return bad;
}

int main(int argc, char** argv) {
  n = atoi(argv[1]); m = atoi(argv[2]);
  unsigned seed = atoi(argv[3]); double secs = atof(argv[4]);
  string init = argc > 5 ? argv[5] : "-";
  double T0 = argc > 6 ? atof(argv[6]) : 2.0, T1 = argc > 7 ? atof(argv[7]) : 0.25;
  mt19937_64 rng(seed);
  int h = (n + 1) / 2;
  vector<int> ins; vector<int> want;
  for (int x = 0; x < (1 << n); x++) { int pc = __builtin_popcount(x); if (pc == h - 1) { ins.push_back(x); want.push_back(0);} else if (pc == h) { ins.push_back(x); want.push_back(1);} }
  int N = ins.size(); W = (N + 63) / 64;
  for (int k = 0; k < N; k++) {
    for (int c = 0; c < n; c++) if ((ins[k] >> c) & 1) X[c][k / 64] |= 1ULL << (k % 64);
    if (want[k]) WANT[k / 64] |= 1ULL << (k % 64);
    MASK[k / 64] |= 1ULL << (k % 64);
  }
  vector<pair<int,int>> initc; int initout = -1;
  if (init != "-") {
    FILE* f = fopen(init.c_str(), "r"); char line[4096];
    while (fgets(line, sizeof line, f)) {
      if (line[0] == '#') continue;
      if (!strncmp(line, "n=", 2)) { sscanf(strstr(line, "out=") , "out=%d", &initout); continue; }
      int a, b; char* p = line;
      while (*p) { if (sscanf(p, "(%d,%d)", &a, &b) == 2) { initc.push_back({a, b}); p = strchr(p, ')'); if (!p) break; } p++; }
    }
    fclose(f);
  }
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  auto rpair = [&] { int i = rng() % n, j = rng() % (n - 1); if (j >= i) j++; if (i > j) swap(i, j); return make_pair(i, j); };
  int best = 1 << 30; long long iters = 0; int restarts = 0;
  while (el() < secs) {
    Net cur; cur.out = (n - 1) / 2;
    if (!initc.empty()) {
      cur.c = initc; cur.out = initout;
      while ((int)cur.c.size() > m) cur.c.erase(cur.c.begin() + rng() % cur.c.size());
    } else { for (int k = 0; k < m; k++) cur.c.push_back(rpair()); cur.out = rng() % n; }
    int cc = cost(cur);
    double runtime = 20.0 + (restarts % 4) * 20.0; double rs = el();
    long long it = 0;
    while (el() < secs && el() - rs < runtime) {
      double fr = (el() - rs) / runtime; double T = T0 * pow(T1 / T0, fr);
      Net nx = cur; int mv = rng() % 10;
      if (mv < 5) { nx.c[rng() % m] = rpair(); }
      else if (mv < 7) { int k = rng() % m; if (rng() & 1) nx.c[k].first = rng() % nx.c[k].second; else nx.c[k].second = nx.c[k].first + 1 + rng() % (n - 1 - nx.c[k].first); }
      else if (mv < 9) { int k = rng() % (m - 1); swap(nx.c[k], nx.c[k + 1]); }
      else { nx.out = rng() % n; }
      int nc = cost(nx); it++;
      if (nc <= cc || (double)(rng() >> 11) / 9007199254740992.0 < exp((cc - nc) / T)) { cur = nx; cc = nc; }
      if (cc < best) {
        best = cc; printf("[%.0fs] seed=%u restart=%d best_fail=%d\n", el(), seed, restarts, best);
        if (best == 0 || best <= 12) { printf("NET n=%d m=%d out=%d fail=%d:", n, m, cur.out, cc); for (auto& p : cur.c) printf(" (%d,%d)", p.first, p.second); printf("\n"); }
        fflush(stdout);
        if (best == 0) { printf("FOUND\n"); return 0; }
      }
    }
    iters += it; restarts++;
  }
  printf("END seed=%u n=%d m=%d best_fail=%d restarts=%d iters=%lld\n", seed, n, m, best, restarts, iters);
}

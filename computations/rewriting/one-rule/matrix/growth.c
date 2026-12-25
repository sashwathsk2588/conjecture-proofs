/* Exact longest derivation length of  u 132k v -> u 2313(k-1) v  (k>=1)
 * over all start strings in {1,2,3}^n, and from these over {0,1,2,3}^n.
 *
 * Exactness reductions:
 *  - a token 0 is never part of a redex and never changes, so
 *    dh(x 0 y) = dh(x) + dh(y);
 *  - tokens before the first 1 never change (every write starts at a 1).
 * The second mode, "rightmost", follows only the rightmost redex; it is a lower
 * bound, compared here with the exact value.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define MAXLEN 60000
#define TBITS 27
#define TSIZE (1u << TBITS)

typedef struct { uint64_t off; uint32_t len; uint32_t val; } Slot;
static Slot *tab;
static unsigned char *arena;
static uint64_t arena_cap = 3ULL << 30, arena_used = 0;
static uint32_t entries = 0;

static uint64_t hashs(const unsigned char *s, int n) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < n; i++) { h ^= s[i] + 1; h *= 1099511628211ULL; }
    return h ^ (h >> 29);
}

static uint32_t dh(const unsigned char *s, int n);

/* dh of an arbitrary string: split at zeros, strip to the first 1 */
static uint64_t dh_split(const unsigned char *s, int n) {
    uint64_t total = 0;
    int i = 0;
    while (i < n) {
        while (i < n && s[i] != 1) i++;
        int j = i;
        while (j < n && s[j] != 0) j++;
        if (j - i >= 4) total += dh(s + i, j - i);
        i = j;
    }
    return total;
}

static uint32_t dh(const unsigned char *s, int n) {
    uint64_t h = hashs(s, n);
    uint32_t p = (uint32_t)h & (TSIZE - 1);
    while (tab[p].len) {
        if (tab[p].len == (uint32_t)n && !memcmp(arena + tab[p].off, s, n)) return tab[p].val;
        p = (p + 1) & (TSIZE - 1);
    }
    uint32_t best = 0;
    unsigned char *t = NULL;
    for (int i = 0; i + 3 < n; i++) {
        if (s[i] == 1 && s[i+1] == 3 && s[i+2] == 2 && s[i+3] >= 1) {
            if (n + 1 > MAXLEN) { fprintf(stderr, "string too long\n"); exit(2); }
            if (!t) t = malloc(n + 1);
            memcpy(t, s, i);
            t[i] = 2; t[i+1] = 3; t[i+2] = 1; t[i+3] = 3; t[i+4] = s[i+3] - 1;
            memcpy(t + i + 5, s + i + 4, n - i - 4);
            uint64_t v = 1 + dh_split(t, n + 1);
            if (v > 0xffffffffULL) { fprintf(stderr, "overflow\n"); exit(2); }
            if (v > best) best = (uint32_t)v;
        }
    }
    free(t);
    /* table may have changed during recursion: probe again */
    p = (uint32_t)h & (TSIZE - 1);
    while (tab[p].len) p = (p + 1) & (TSIZE - 1);
    if (entries > TSIZE / 4 * 3 || arena_used + n > arena_cap) {
        fprintf(stderr, "memo full (%u entries, %llu bytes)\n", entries, (unsigned long long)arena_used);
        exit(3);
    }
    memcpy(arena + arena_used, s, n);
    tab[p].off = arena_used; tab[p].len = n; tab[p].val = best;
    arena_used += n; entries++;
    return best;
}

static uint64_t rightmost(const unsigned char *s0, int n, uint64_t cap) {
    static unsigned char s[MAXLEN + 8];
    memcpy(s, s0, n);
    uint64_t steps = 0;
    int i = n - 4;
    while (i >= 0) {
        if (s[i] == 1 && s[i+1] == 3 && s[i+2] == 2 && s[i+3] >= 1) {
            if (n + 1 >= MAXLEN || steps >= cap) return cap;
            memmove(s + i + 5, s + i + 4, n - i - 4);
            s[i+4] = s[i+3] - 1; s[i] = 2; s[i+1] = 3; s[i+2] = 1; s[i+3] = 3;
            n++; steps++;
            /* a new redex starts at i+2 at the earliest to the right; restart there */
            i = i + 4 > n - 4 ? n - 4 : i + 4;
        } else i--;
    }
    return steps;
}

static void str(const unsigned char *s, int n, char *out) {
    for (int i = 0; i < n; i++) out[i] = '0' + s[i];
    out[n] = 0;
}

int main(int argc, char **argv) {
    int nmax = argc > 1 ? atoi(argv[1]) : 14;
    tab = calloc(TSIZE, sizeof(Slot));
    arena = malloc(arena_cap);
    if (!tab || !arena) { fprintf(stderr, "no memory\n"); return 1; }
    uint64_t f123[64] = {0}, f0123[64] = {0};
    char arg123[64][64] = {{0}}, arg0123[64][64] = {{0}};
    time_t t0 = time(NULL);
    printf(" n  max{123}  max{0123}  rightmost{123}  maximiser{123}  maximiser{0123}  memo  sec\n");
    for (int n = 1; n <= nmax; n++) {
        unsigned char w[64];
        uint64_t total = 1; for (int i = 0; i < n; i++) total *= 3;
        uint64_t best = 0, rbest = 0;
        for (int i = 0; i < n; i++) w[i] = 1;
        str(w, n, arg123[n]);
        for (uint64_t c = 0; c < total; c++) {
            uint64_t d = dh_split(w, n);
            if (d > best) { best = d; str(w, n, arg123[n]); }
            uint64_t r = rightmost(w, n, 1000000000ULL);
            if (r > rbest) rbest = r;
            for (int i = n - 1; i >= 0; i--) { if (w[i] < 3) { w[i]++; break; } w[i] = 1; }
        }
        f123[n] = best;
        /* {0123}^n: either no 0, or first block of length i, then 0, then rest */
        f0123[n] = best; strcpy(arg0123[n], arg123[n]);
        for (int i = 0; i < n; i++) {
            uint64_t v = (i ? f123[i] : 0) + f0123[n - 1 - i];
            if (v > f0123[n]) {
                f0123[n] = v;
                snprintf(arg0123[n], 64, "%s0%s", i ? arg123[i] : "", arg0123[n - 1 - i]);
            }
        }
        printf("%2d %9llu %10llu %15llu  %s  %s  %u  %ld\n", n, (unsigned long long)best,
               (unsigned long long)f0123[n], (unsigned long long)rbest, arg123[n], arg0123[n],
               entries, (long)(time(NULL) - t0));
        fflush(stdout);
    }
    return 0;
}

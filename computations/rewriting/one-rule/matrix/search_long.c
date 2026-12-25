/* Lower bounds on the longest derivation length for long start strings:
 * local search over {1,2,3}^n, following only the rightmost redex.
 * (Rightmost equals the exact maximum for n <= 16, see growth.c.)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define MAXLEN 400000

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
            i = i + 4 > n - 4 ? n - 4 : i + 4;
        } else i--;
    }
    return steps;
}

int main(void) {
    const uint64_t cap = 390000;
    unsigned char best[64] = {0}, w[64];
    uint64_t prev = 0;
    srand(1);
    time_t start = time(NULL);
    for (int n = 16; n <= 40; n++) {
        uint64_t b = 0; unsigned char bn[64];
        time_t t0 = time(NULL);
        long it = 0;
        while (time(NULL) - t0 < 6) {
            /* seed: previous champion plus one letter, or random */
            if (n > 16 && (rand() & 3)) {
                int pos = rand() % n;
                memcpy(w, best, pos); w[pos] = 1 + rand() % 3;
                memcpy(w + pos + 1, best + pos, n - 1 - pos);
            } else for (int i = 0; i < n; i++) w[i] = 1 + rand() % 3;
            uint64_t cur = rightmost(w, n, cap);
            for (int k = 0; k < 4000; k++, it++) {
                unsigned char save[64]; memcpy(save, w, n);
                int m = 1 + rand() % 3;
                for (int q = 0; q < m; q++) w[rand() % n] = 1 + rand() % 3;
                uint64_t v = rightmost(w, n, cap);
                if (v >= cur) cur = v; else memcpy(w, save, n);
                if (cur >= cap) break;
            }
            if (cur > b) { b = cur; memcpy(bn, w, n); }
            if (b >= cap) break;
        }
        memcpy(best, bn, n);
        char out[64]; for (int i = 0; i < n; i++) out[i] = '0' + bn[i]; out[n] = 0;
        printf("%2d %8llu%s ratio=%.3f  %s\n", n, (unsigned long long)b, b >= cap ? " (CAP)" : "",
               prev ? (double)b / prev : 0.0, out);
        fflush(stdout);
        prev = b;
        if (b >= cap || time(NULL) - start > 170) break;
    }
    return 0;
}

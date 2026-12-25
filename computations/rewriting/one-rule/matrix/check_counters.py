#!/usr/bin/env python3
"""Exhaustive check of the three counter claims on all lists over {0..5} of
length <= 8, every step u 1 3 2 k v -> u 2 3 1 3 (k-1) v with k >= 1."""
import itertools

def M1(t):
    return sum(x - 3 for x in t if x >= 4)

def M2(t):
    n = len(t)
    return sum(1 for i in range(n)
               if t[i] == 2 and (i + 1 >= n or t[i + 1] != 3)
               and not (i >= 2 and t[i - 1] == 3 and t[i - 2] in (0, 1)))

def M3(t):
    n = len(t)
    return sum(1 for i in range(n) if t[i] == 1 and (i + 1 >= n or t[i + 1] != 3))

def main(maxlen=8):
    steps = 0
    bad = {}
    for n in range(4, maxlen + 1):
        for t in itertools.product(range(6), repeat=n):
            for i in range(n - 3):
                if not (t[i] == 1 and t[i + 1] == 3 and t[i + 2] == 2 and t[i + 3] >= 1):
                    continue
                k = t[i + 3]
                u = t[:i] + (2, 3, 1, 3, k - 1) + t[i + 4:]
                f3 = i + 4 < n and t[i + 4] == 3
                steps += 1
                a, b, c = M1(u) - M1(t), M2(u) - M2(t), M3(u) - M3(t)
                claims = {"M1 never increases": a <= 0,
                          "M1 strict on k>=4": k < 4 or a < 0}
                if k <= 3:
                    claims["M2 no increase on k<=3"] = b <= 0
                if k == 2 and not f3:
                    claims["M2 strict on k=2, non-3 next"] = b < 0
                if k == 3 or (k in (1, 2) and f3):
                    claims["M3 unchanged on k=3 / k=2,3 / k=1,3"] = c == 0
                if k == 1 and not f3:
                    claims["M3 strict on k=1, non-3 next"] = c < 0
                for name, ok in claims.items():
                    if not ok and name not in bad:
                        bad[name] = (t, u, i, k, (a, b, c))
    print("lengths 4..%d over {0..5}: steps checked: %d" % (maxlen, steps))
    for name, w in bad.items():
        print("COUNTEREXAMPLE", name, "t=%s u=%s pos=%d k=%d dM=%s" % w)
    if not bad:
        print("no counterexample to any of the claims")

if __name__ == "__main__":
    main()

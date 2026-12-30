#!/usr/bin/env python3
"""Cycles of the map T on the Gaussian integers (Section 9 of the paper).

T(z) = z/(1+i) if 1+i divides z, and 3z + u(z) otherwise, where u(z) is the unit
congruent to z modulo (1+i)^3.  For every odd starting point a+bi with |a|,|b| <= R
the orbit is followed until it enters a cycle.  Prints the number of starting points,
and for each cycle its length, its number of odd points and the share of starting
points that end in it.

Usage:  python3 cycles_check.py [R]      (default R = 120)
"""
import sys
from collections import Counter

def T(a, b):
    if (a + b) % 2 == 0:                      # even: divide by 1+i
        return (a + b) // 2, (b - a) // 2
    s = 1 if (a + b) % 4 == 1 else -1         # odd: the unit u(z) of Lemma 2.1
    return (3 * a + s, 3 * b) if a % 2 else (3 * a, 3 * b + s)

def main(R):
    label = {}                                # point -> representative of its final cycle
    cycles = {}                               # representative -> list of the cycle's points
    ends = Counter()
    starts = 0
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            if (a + b) % 2 == 0:
                continue
            starts += 1
            path, seen, z = [], {}, (a, b)
            while z not in label and z not in seen:
                seen[z] = len(path); path.append(z); z = T(*z)
            if z in label:
                rep = label[z]
            else:
                cyc = path[seen[z]:]
                rep = min(cyc)
                cycles[rep] = cyc
            for p in path:
                label[p] = rep
            ends[rep] += 1
    print(f"R = {R}: {starts} odd starting points, {len(cycles)} cycles")
    for rep, n in sorted(ends.items(), key=lambda t: -t[1]):
        cyc = cycles[rep]
        odd = sum(1 for (x, y) in cyc if (x + y) % 2)
        small = min(cyc, key=lambda p: (p[0] * p[0] + p[1] * p[1], p))
        print(f"  cycle through {small[0]}{small[1]:+d}i: length {len(cyc)}, {odd} odd points, "
              f"{n} starting points ({100 * n / starts:.2f}%)")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 120)

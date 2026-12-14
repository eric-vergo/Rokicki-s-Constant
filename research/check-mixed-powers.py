#!/usr/bin/env python3
"""Certify close returns of two integer powers acting on the same Rokicki value."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from consecutive_primes import primes_from


def prefix(bits):
    primes = itertools.islice(primes_from(3, segment=65536), bits)
    return int("".join("1" if p % 4 == 3 else "0" for p in primes), 2)


def orbit(base, height, numerator, bits):
    """Floor the shifted lower endpoint at 64 fractional bits, then reduce mod one."""
    power = base
    index = 1
    while power <= 1 << height:
        value = ((power * numerator) >> (bits - 64)) % (1 << 64)
        yield index, (power - 1).bit_length(), value
        index += 1
        power *= base


def full_depth(n, m, numerator, bits):
    """Bound the entire interval by its distance to the nearest integer at the midpoint."""
    d = abs((1 << n) - 3**m)
    unit = 1 << (bits + 1)
    r = (d * (2 * numerator + 1)) % unit
    radius = min(r, unit - r)
    if radius <= d or (radius - d).bit_length() != (radius + d).bit_length():
        raise ArithmeticError("increase prefix precision")
    return bits + 1 - radius.bit_length()


def main():
    height = 4096
    bits = height + 128
    numerator = prefix(bits)
    powers = list(orbit(3, height, numerator, bits))
    best = {}
    hits = {t: [0, None] for t in (4, 10, 20, 100)}
    pairs = 0
    unit = 1 << 64
    for n, _, x in orbit(2, height, numerator, bits):
        for m, j, y in powers:
            h = max(n, j)
            distance = abs(x - y)
            distance = min(distance, unit - distance)
            # Each exact phase differs from its truncated lower endpoint by <2 units.
            # Their signed difference therefore changes by <2 units, also on the circle.
            if distance > 2 and (distance - 2).bit_length() == (distance + 2).bit_length():
                depth = 64 - distance.bit_length()
            else:
                depth = full_depth(n, m, numerator, bits)
            if max(n, m) <= 32 and full_depth(n, m, numerator, bits) != depth:
                raise ArithmeticError("independent interval check failed")
            pairs += 1
            shell = (h - 1).bit_length()
            best[shell] = max(best.get(shell, (-1, 0, 0)), (depth, n, m))
            for t, row in hits.items():
                if depth * t >= h:
                    row[0] += 1
                    row[1] = max(row[1] or (0, 0, 0, 0), (h, n, m, depth))
    print("prefix bits, pairs", bits, pairs)
    for shell, row in sorted(best.items()):
        print("shell upper, best (depth, n, m)", 1 << shell, row)
    for t, row in hits.items():
        print("t, count, last (height, n, m, depth)", t, *row)


if __name__ == "__main__":
    main()

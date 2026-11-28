"""Exact finite precision certificates for the cross-base bias at the run near prime 383."""

# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

from fractions import Fraction

from consecutive_primes import is_prime, small_primes


def certified_cost(radix, bits, seed, depth):
    """Enclose all first-mismatch distances and certify the least sufficient precision."""
    scale = Fraction(2 * (radix - 1), radix - 2)

    def weight(index):
        return scale * (Fraction(1, 2 ** (index + 1)) - Fraction(1, 2 * radix**index))

    def tail(start):
        return scale * (Fraction(1, 2**start)
                        - Fraction(radix, 2 * (radix - 1) * radix**start))

    partial = [Fraction(0)]
    for index, bit in enumerate(bits):
        partial.append(partial[-1] + bit * weight(index))
    actual_low = partial[-1]
    actual_high = actual_low + tail(len(bits))
    gaps = []
    for index in range(seed, depth):
        # With the bit flipped, all later weights are positive. Both extremes are attained.
        low = partial[index] + (1 - bits[index]) * weight(index)
        high = low + tail(index + 1)
        if high < actual_low:
            gaps.append((actual_low - high, actual_high - high))
        elif actual_high < low:
            gaps.append((low - actual_high, low - actual_low))
        else:
            raise ValueError("The observed digits do not separate this mismatch interval.")

    lower_gap = min(low for low, _ in gaps)
    upper_gap = min(high for _, high in gaps)
    precision = 0
    while Fraction(1, 2**precision) >= lower_gap:
        precision += 1
    if precision and Fraction(1, 2 ** (precision - 1)) < upper_gap:
        raise ValueError("The distance bounds straddle a binary precision threshold.")
    return precision


def main():
    primes = small_primes(1800)[1:201]
    assert primes == [p for p in range(3, 1801, 2) if is_prime(p)][:200]
    bits = [int(p % 4 == 3) for p in primes]
    assert primes[74:81] == [383, 389, 397, 401, 409, 419, 421]
    cases = [(20, 74), (20, 75), (20, 77), (20, 79), (76, 77)]
    expected = {3: [74, 78, 78, 79, 76], 4: [74, 78, 78, 80, 76], 8: [74, 79, 79, 80, 77]}
    print("seed depth run_end radix_3 radix_4 radix_8")
    for index, (seed, depth) in enumerate(cases):
        end = next(j for j in range(depth + 1, len(bits)) if bits[j] != bits[depth])
        costs = [certified_cost(b, bits, seed, depth) for b in expected]
        assert costs == [row[index] for row in expected.values()]
        print(seed, depth, end, *costs)


if __name__ == "__main__":
    main()

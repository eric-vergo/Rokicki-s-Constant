"""Exact bounded-preperiod stammering counts on an observed binary prefix."""

# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

from fractions import Fraction

import numpy as np


class WordRanks:
    """Equal ranks mean equal substrings at each power-of-two length."""

    def __init__(self, digits):
        self.size = len(digits)
        self.levels = [np.asarray(digits, dtype=np.int32)]
        width = 1
        while 2 * width <= self.size:
            ranks = self.levels[-1]
            left, right = ranks[:-width], ranks[width:]
            order = np.lexsort((right, left))
            changes = ((left[order[1:]] != left[order[:-1]]) |
                       (right[order[1:]] != right[order[:-1]]))
            classes = np.empty(len(order), dtype=np.int32)
            classes[order[0]] = 0
            classes[order[1:]] = np.cumsum(changes, dtype=np.int32)
            self.levels.append(classes)
            width *= 2

    def common_length(self, i, j, backwards=False):
        """Common prefix at i,j or common suffix ending just before i,j."""
        limit = i if backwards else self.size - j
        length = 0
        # Doubling first avoids walking every large rank on short matches.
        level = 0
        while 1 << level <= limit:
            width = 1 << level
            start = i - width if backwards else i
            if self.levels[level][start] != self.levels[level][start + j - i]:
                break
            length = width
            level += 1
        for power in range(level - 1, -1, -1):
            width = 1 << power
            if length + width > limit:
                continue
            start = i - length - width if backwards else i + length
            if self.levels[power][start] == self.levels[power][start + j - i]:
                length += width
        return length


def period_counts(ranks, period, factor, denominator):
    """Count every allowed start, including inconclusive right-censored starts."""
    end = ranks.size - period
    last_start = min(factor * period, end - 1)
    threshold = (period + denominator - 1) // denominator
    matches = []
    qualified = censored = at_zero = 0
    # Every matching interval of threshold comparisons contains a multiple of
    # threshold. Extend that comparison both ways and skip its remaining probes.
    probe = 0
    last_probe = min(end - 1, last_start + threshold - 1)
    while probe <= last_probe:
        right = probe + ranks.common_length(probe, probe + period)
        if right > probe:
            left = probe - ranks.common_length(probe, probe + period, backwards=True)
            last = min(last_start, right - threshold)
            if left <= last:
                count = last - left + 1
                qualified += count
                censored += count if right == end else 0
                at_zero += int(left == 0)
                matches.append({"first_start": left, "last_start": last,
                                "match_end": right, "censored": right == end})
        probe = (right // threshold + 1) * threshold
    trailing = ranks.common_length(end, ranks.size, backwards=True)
    first_unknown = max(end - trailing, end - threshold + 1)
    unknown = max(0, last_start - first_unknown + 1)
    tested = last_start + 1
    return {"period": period, "tested": tested, "qualifying": qualified,
            "qualifying_censored": censored, "qualifying_at_zero": at_zero,
            "censored_below": unknown, "confirmed_below": tested - qualified - unknown,
            "matches": matches}


def census(digits, max_period, factor, denominator):
    """LCP(U,U+P) ≥ ceil(P/D), with U ≤ C·P and both starts observed."""
    ranks = WordRanks(digits)
    periods = [period_counts(ranks, p, factor, denominator) for p in range(1, max_period + 1)]
    fields = ("tested", "qualifying", "qualifying_censored", "qualifying_at_zero",
              "censored_below", "confirmed_below")
    witnesses = []
    for row in periods:
        period = row["period"]
        for match in row["matches"]:
            start = match["first_start"]
            overlap = match["match_end"] - start
            witnesses.append({"period": period, "start": start, "overlap": overlap,
                              "observed_exponent": str(Fraction(period + overlap, period)),
                              "censored": match["censored"]})
    largest_period = max(witnesses, key=lambda w: (w["period"], w["overlap"]), default=None)
    largest_exponent = max(witnesses, key=lambda w: Fraction(w["observed_exponent"]), default=None)
    # All starts through C·P have at least ceil(P/D) comparisons in the data.
    complete_through = min(max_period, denominator * len(digits) // (denominator * (factor + 1) + 1))
    return {"digits": len(digits), "max_period": max_period, "preperiod_factor": factor,
            "overlap_denominator": denominator,
            "totals": {field: sum(row[field] for row in periods) for field in fields},
            "fully_observed_threshold_through_period": complete_through,
            "largest_qualifying_period_witness": largest_period,
            "largest_observed_exponent_witness": largest_exponent,
            "qualifying_periods": [row["period"] for row in periods if row["qualifying"]],
            "periods": periods}


def balance_screen(digits, periods, factor, denominator):
    """Compare overlap counts before comparing words, on fully observed pairs."""
    prefix = np.empty(len(digits) + 1, dtype=np.int64)
    prefix[0] = 0
    np.cumsum(digits, dtype=np.int64, out=prefix[1:])
    totals = dict(fully_observed=0, equal_overlap_counts=0,
                  exact_matches=0, exact_balanced_period=0)
    for row in periods:
        p = row["period"]
        h = (p + denominator - 1) // denominator
        last = min(factor * p, len(digits) - p - h)
        if last < 0:
            continue
        count = last + 1
        left = prefix[h:h+count] - prefix[:count]
        right = prefix[p+h:p+h+count] - prefix[p:p+count]
        totals["fully_observed"] += count
        totals["equal_overlap_counts"] += int(np.count_nonzero(left == right))
        for span in row["matches"]:
            u, v = span["first_start"], span["last_start"] + 1
            totals["exact_matches"] += v - u
            ones = prefix[u+p:v+p] - prefix[u:v]
            totals["exact_balanced_period"] += int(np.count_nonzero(2 * ones == p))
    return totals

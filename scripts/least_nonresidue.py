#!/usr/bin/env python3
"""Census of least quadratic nonresidues of prime moduli over disjoint ranges.

For an odd prime P, the least nonresidue l(P) is the least positive integer that is not a
square modulo P. It is always prime. It is computed here by Euler's criterion,
q^((P-1)/2) = -1 (mod P), tested on q = 2, 3, 5, 7, ... in turn. The primes P come from the
segmented sieve of scripts/consecutive_primes.py. Every count is an exact integer.

Population. Each --range LO:HI is a half-open interval [LO, HI) of prime moduli P. The prime
P = 2 is excluded. An odd prime is eligible when 2 is a square modulo it, that is, when
l(P) > 2 (equivalently P = 1 or 7 mod 8). Only eligible primes enter the census below. The
event to predict is "l(P) = 3 mod 4". Write r_1 = 3 < r_2 = 5 < ... for the odd primes.
Rokicki's constant rho is the limiting proportion of eligible primes with l(P) = 3 mod 4.

Prediction from the first N odd primes (--tests N, default 2). The rule learns whether 2,
r_1, ..., r_N are squares modulo P. If one of them is a nonsquare, the first such prime is
l(P), and the rule answers exactly. Otherwise P is unresolved (l(P) > r_N) and the rule
answers with the residue of the next untested prime r_(N+1) modulo 4. In other words it
predicts "yes" exactly when min(l(P), r_(N+1)) = 3 mod 4. No probability enters the rule.
Its limiting proportion of disagreements among eligible primes is the distance from rho to
the nearest multiple of 2^-N. By quadratic reciprocity the rule depends only on the class
of P modulo Q_N = 8 r_1 ... r_N, apart from the primes dividing Q_N. With --by-class the
census is also split by that class. For every eligible P coprime to Q_N the first tested nonsquare read off
the class by reciprocity is compared with the one found by Euler's criterion. The number of mismatches is
reported and is always 0.

Prediction from a fixed modulus (--modulus M). The rule sees only P mod M. If 4 does not
divide M it predicts "yes" for every P. Otherwise let K be the number of initial odd primes
r_1, ..., r_K that divide M. Their signs are read off P mod M by reciprocity, and the rule
is the one for N = K. For a prime P dividing M the class contains P alone, and the answer
min(l(P), r_(K+1)) = 3 mod 4 is used. The census is split by the class of P modulo M.

Per class. For each occupied class the census reports the eligible primes with "yes" and
"no" outcomes, in that order. Taking the smaller of the two counts in every class and
adding gives the fewest disagreements that any rule using only that class can make on the
primes counted. This in-sample minimum is a finite check on the rule, not a prediction.

Disjoint ranges. Every count over disjoint ranges adds up to the count over their union,
and the "total" block is that sum. The class counts are summed before the in-sample
minimum of the total is taken.

Usage:
    python3 scripts/least_nonresidue.py [--tests N | --modulus M] [--by-class]
            [--range LO:HI ...] [--json]

Examples:
    python3 scripts/least_nonresidue.py --tests 2 --by-class --range 0:10^6
    python3 scripts/least_nonresidue.py --tests 0 --range 0:10^5 --range 10^5:10^6
    python3 scripts/least_nonresidue.py --modulus 60 --range 0:10^6

Only occupied classes are tabulated. A class modulus exceeding the interpreter's decimal
conversion limit is printed exactly as a hexadecimal string prefixed by 0x.

Dependencies: Python 3 standard library only. Output is deterministic.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
"""

import argparse
import importlib.util
import json
import math
import sys
from collections import Counter
from pathlib import Path


def _load_sieve_module():
    """Load scripts/consecutive_primes.py by path, so that the script also runs under -I."""
    path = Path(__file__).resolve().with_name("consecutive_primes.py")
    spec = importlib.util.spec_from_file_location("_consecutive_primes", path)
    module = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True  # leave no __pycache__ next to the scripts
    spec.loader.exec_module(module)
    return module


_cp = _load_sieve_module()
primes_from = _cp.primes_from
small_primes = _cp.small_primes
parse_range = _cp.parse_range
DEFAULT_SEGMENT = _cp.DEFAULT_SEGMENT

def display_modulus(value):
    """Keep ordinary integer output; use lossless hexadecimal for very large products."""
    try:
        str(value)
    except ValueError:
        return hex(value)
    return value


class PrimeList:
    """The primes in increasing order, extended on demand."""

    def __init__(self, limit=1 << 12):
        self.limit = limit
        self.primes = small_primes(limit)

    def odd(self, k):
        """The odd primes r_1, ..., r_k."""
        while len(self.primes) < k + 1:
            self.limit *= 2
            self.primes = small_primes(self.limit)
        return self.primes[1:k + 1]

    def __iter__(self):
        i = 0
        while True:
            if i == len(self.primes):
                self.limit *= 2
                self.primes = small_primes(self.limit)
            yield self.primes[i]
            i += 1


def least_nonresidue(p, primes):
    """l(p) for an odd prime p, by Euler's criterion on successive primes."""
    half = (p - 1) // 2
    for q in primes:
        if pow(q, half, p) == p - 1:
            return q
    raise AssertionError("unreachable: the primes are unbounded")


def class_sign_is_square(r, c):
    """Whether the odd prime r is a square modulo the primes P = c (mod M), for 4 | M, r | M.

    By quadratic reciprocity, (r/P) = (P/r) unless P and r are both 3 modulo 4, and
    P = c modulo both r and 4.
    """
    legendre_square = pow(c % r, (r - 1) // 2, r) == 1
    flip = c % 4 == 3 and r % 4 == 3
    return legendre_square != flip


class Rule:
    """The prediction rule: tested odd primes, next prime, and the modulus of its classes."""

    def __init__(self, primes, tests=None, modulus=None, by_class=False):
        if modulus is None:
            self.mode = "tests"
            self.k = tests
            tested = primes.odd(tests)
            self.class_modulus = 8 * math.prod(tested) if by_class else None
            self.reciprocity = by_class
        else:
            self.mode = "modulus"
            self.modulus = modulus
            self.k = 0
            if modulus % 4 == 0:
                while modulus % primes.odd(self.k + 1)[-1] == 0:
                    self.k += 1
            self.class_modulus = modulus
            self.reciprocity = modulus % 4 == 0
        self.tested = primes.odd(self.k)
        self.next_prime = primes.odd(self.k + 1)[-1]
        self.unresolved_answer = self.next_prime % 4 == 3
        self._class_cache = {}

    def predict(self, ell):
        """The answer of the rule, computed from l(P): min(l(P), r_(K+1)) = 3 mod 4."""
        return min(ell, self.next_prime) % 4 == 3

    def class_first_nonsquare(self, c):
        """The first tested nonsquare in an occupied class, including exceptional primes."""
        if c not in self._class_cache:
            divisor = math.gcd(c, self.class_modulus)
            if divisor == 1:
                first = next((r for r in self.tested if not class_sign_is_square(r, c)), None)
            else:
                # A prime in a nonunit class is uniquely given by gcd(c, modulus).
                first = next((r for r in self.tested
                              if pow(r, (divisor - 1) // 2, divisor) == divisor - 1), None)
            self._class_cache[c] = first
        return self._class_cache[c]

    def describe(self):
        out = {"mode": self.mode, "tested_primes": self.tested, "next_prime": self.next_prime,
               "unresolved_prediction": "yes" if self.unresolved_answer else "no",
               "class_modulus": display_modulus(self.class_modulus)}
        if self.mode == "tests":
            out["tests"] = self.k
        else:
            out["modulus"] = display_modulus(self.modulus)
            out["initial_primes_dividing_modulus"] = self.k
        return out


def empty_block():
    return {"primes": 0, "excluded_two": 0, "ineligible": 0, "eligible": 0,
            "yes": 0, "no": 0, "resolved": 0, "unresolved": 0, "unresolved_yes": 0,
            "unresolved_no": 0, "disagreements": 0, "least_nonresidues": Counter(),
            "exceptional": 0, "reciprocity_mismatches": 0, "classes": {}}


def census(rule, lo, hi, primes, segment):
    """Exact counts for the prime moduli in [lo, hi)."""
    out = empty_block()
    threshold = rule.tested[-1] if rule.tested else 2
    q = rule.class_modulus
    for p in primes_from(lo, hi, segment):
        out["primes"] += 1
        if p == 2:
            out["excluded_two"] += 1
            continue
        ell = least_nonresidue(p, primes)
        if ell == 2:
            out["ineligible"] += 1
            continue
        out["eligible"] += 1
        out["least_nonresidues"][ell] += 1
        yes = ell % 4 == 3
        out["yes" if yes else "no"] += 1
        if ell <= threshold:
            out["resolved"] += 1
        else:
            out["unresolved"] += 1
            out["unresolved_yes" if yes else "unresolved_no"] += 1
        answer = rule.predict(ell)
        if q is not None:
            c = p % q
            first = rule.class_first_nonsquare(c)
            if math.gcd(c, q) != 1:
                out["exceptional"] += 1
            elif first != (ell if ell <= threshold else None):
                out["reciprocity_mismatches"] += 1
            answer = rule.unresolved_answer if first is None else first % 4 == 3
            cell = out["classes"].setdefault(c, [0, 0])
            cell[0 if yes else 1] += 1
        if answer != yes:
            out["disagreements"] += 1
    return out


def add_blocks(blocks):
    total = empty_block()
    for b in blocks:
        for key, value in b.items():
            if key == "least_nonresidues":
                total[key].update(value)
            elif key == "classes":
                for c, (y, n) in value.items():
                    cell = total["classes"].setdefault(c, [0, 0])
                    cell[0] += y
                    cell[1] += n
            else:
                total[key] += value
    return total


def finish(block, rule, with_classes):
    """The JSON form of a block: sorted keys and the in-sample minimum over classes."""
    out = {k: v for k, v in block.items() if k not in ("least_nonresidues", "classes")}
    hist = sorted(block["least_nonresidues"].items())
    out["least_nonresidues"] = {str(ell): n for ell, n in hist}
    if rule.class_modulus is not None:
        out["class_minimum_disagreements"] = sum(min(y, n) for y, n in block["classes"].values())
        out["occupied_classes"] = len(block["classes"])
        if with_classes:
            rows = []
            for c in sorted(block["classes"]):
                y, n = block["classes"][c]
                unit = math.gcd(c, rule.class_modulus) == 1
                first = rule.class_first_nonsquare(c)
                predicted = rule.unresolved_answer if first is None else first % 4 == 3
                rows.append({"class": c, "unit": unit, "yes": y, "no": n,
                             "first_nonsquare": first, "unresolved": first is None,
                             "prediction": "yes" if predicted else "no"})
            out["by_class"] = rows
    return out


def print_block(b, rule):
    print(f"primes in range: {b['primes']}; excluded P = 2: {b['excluded_two']}; "
          f"odd primes with 2 a nonsquare: {b['ineligible']}; eligible: {b['eligible']}")
    print(f"eligible with l(P) = 3 mod 4 (yes): {b['yes']}; with l(P) = 1 mod 4 (no): {b['no']}")
    print(f"resolved by the tested primes: {b['resolved']}; unresolved: {b['unresolved']} "
          f"(yes {b['unresolved_yes']}, no {b['unresolved_no']})")
    print(f"disagreements of the rule: {b['disagreements']} of {b['eligible']} eligible primes")
    hist = ", ".join(f"{ell}: {n}" for ell, n in b["least_nonresidues"].items())
    print(f"least nonresidues: {hist if hist else 'none'}")
    if rule.class_modulus is not None:
        print(f"classes modulo {display_modulus(rule.class_modulus)}: {b['occupied_classes']} occupied; "
              f"eligible primes dividing the modulus: {b['exceptional']}; "
              f"reciprocity mismatches: {b['reciprocity_mismatches']}")
        print(f"fewest disagreements of any rule on these classes (in-sample): "
              f"{b['class_minimum_disagreements']}")
    if "by_class" in b:
        print()
        print("| class | first nonsquare | prediction | yes | no |")
        print("|---|---|---|---|---|")
        for row in b["by_class"]:
            first = "none" if row["first_nonsquare"] is None else str(row["first_nonsquare"])
            print(f"| {row['class']} | {first} | {row['prediction']} "
                  f"| {row['yes']} | {row['no']} |")


def build_parser():
    ap = argparse.ArgumentParser(
        prog="least_nonresidue.py",
        description="Least quadratic nonresidues of prime moduli over disjoint ranges, "
                    "and the optimal finite prediction of l(P) = 3 mod 4.",
        epilog="See the module docstring for definitions.")
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--tests", type=int, default=None, metavar="N",
                       help="test the first N odd primes (default 2)")
    group.add_argument("--modulus", type=int, default=None, metavar="M",
                       help="use only P mod M, for a positive M")
    ap.add_argument("--by-class", action="store_true",
                    help="split the census by class (modulo Q_N, or modulo M with --modulus)")
    ap.add_argument("--range", dest="ranges", action="append", type=parse_range,
                    metavar="LO:HI", help="half-open range [LO, HI) of prime moduli; "
                    "repeatable, ranges must be disjoint (default 0:10^6)")
    ap.add_argument("--json", action="store_true", help="print one JSON object")
    ap.add_argument("--segment-size", type=int, default=DEFAULT_SEGMENT, help=argparse.SUPPRESS)
    return ap


def main(argv=None):
    ap = build_parser()
    args = ap.parse_args(argv)
    if args.segment_size < 1:
        ap.error("--segment-size must be positive")
    if args.modulus is None:
        tests = 2 if args.tests is None else args.tests
        if tests < 0:
            ap.error("--tests must be nonnegative")
    elif args.modulus < 1:
        ap.error("--modulus must be positive")
    ranges = sorted(args.ranges or [(0, 10 ** 6)])
    for (_, h1), (l2, _) in zip(ranges, ranges[1:]):
        if l2 < h1:
            ap.error("ranges overlap; give disjoint ranges")
    primes = PrimeList()
    rule = (Rule(primes, tests=tests, by_class=args.by_class) if args.modulus is None
            else Rule(primes, modulus=args.modulus))

    blocks = [census(rule, lo, hi, primes, args.segment_size) for lo, hi in ranges]
    total = add_blocks(blocks)
    results = [{"lo": lo, "hi": hi, **finish(b, rule, args.by_class)}
               for (lo, hi), b in zip(ranges, blocks)]
    total_out = finish(total, rule, args.by_class)

    if args.json:
        print(json.dumps({"command": "least_nonresidue", "rule": rule.describe(),
                          "ranges": results, "total": total_out}, indent=1))
        return 0

    d = rule.describe()
    if rule.mode == "tests":
        head = f"N = {rule.k} tested odd primes"
    else:
        head = (f"modulus M = {display_modulus(rule.modulus)}; {rule.k} initial odd primes divide M"
                + ("" if rule.reciprocity else "; 4 does not divide M, so the first sign is undetermined"))
    print(f"## least nonresidue census: {head}\n")
    print(f"Tested odd primes: {', '.join(map(str, rule.tested)) or 'none'}. "
          f"Next untested odd prime: {rule.next_prime} ({rule.next_prime % 4} mod 4), so an "
          f"unresolved prime is predicted \"{d['unresolved_prediction']}\".\n")
    for r in results:
        print(f"### Range [{r['lo']}, {r['hi']})\n")
        print_block(r, rule)
        print()
    if len(results) > 1:
        print(f"### Total over {len(results)} disjoint ranges\n")
        print_block(total_out, rule)
        print()
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""Validate the structure of printed bounds and quoted prefixes without computing rho.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
"""
import re


def parse_output(text, index, prime, bits):
    """Require every output line once, including both prime indices and the binary string."""
    decimal = r"[0-9]+(?:\.[0-9]+)?"
    pattern = (
        r"a\(2\.\.12\) = \[([^\n]+)\]\n"
        + re.escape(f"using primes p_2..p_{index} (p_{index} = {prime}):\n")
        + rf"  rho >= ({decimal})\n  rho <  ({decimal})\n"
        + r"(?:  rho =  ([0-9]+\.[0-9]+)\.\.\.\n)?"
        + re.escape(f"binary expansion: 0.{bits}...\n")
    )
    labels = {10: 9, 20: 19, 30: 29, 40: 39}
    for k, exponent in labels.items():
        pattern += rf"  a\({k}\)/2\^{exponent} = ({decimal})\n"
    match = re.fullmatch(pattern, text)
    if not match:
        raise ValueError(f"unexpected output for prime index {index}: {text!r}")
    terms, lower, upper, value, *sums = match.groups()
    return lower, upper, value, terms, dict(zip(labels, sums))


# Match each printed context independently, without filtering on any expected digit.
BINARY = ("^whose binary expansion `", 10, "…`")
SERIES = (r"^\$\$`\\rho = .* = ", 17, r"\\ldots,")
COMPARATOR = [(r"^\*\*Rokicki's constant\*\* is .* ≈ ", 12, "…")]
REFERENCES = {
    "README.md": [
        ("^    ρ = Σ.* = ", 17, "…"),
        ("^and that the values `", 17, "…`"),
        (r"^blueprint\) and `", 12, "…`"),
    ],
    "RokickiConstant/Defs.lean": [
        SERIES,
        BINARY,
        (r"^/-- \*\*Rokicki's constant\*\* `ρ = ", 17, "…`"),
    ],
    "blueprint/RokickiBlueprint/Introduction.lean": [
        (r"^\*Computed digits\.\* The decimal prefix \$`", 17, r"\\ldots` "),
    ],
    "Comparator/RhoIrrational/Challenge.lean": COMPARATOR,
    "Comparator/RhoIrrational/Solution.lean": COMPARATOR,
}


def references(text, contexts):
    """Return every prefix with its radix, rejecting missing, extra or malformed occurrences."""
    found = []
    for before, width, after in contexts:
        binary = (before, width, after) == BINARY
        digits = "[01]" if binary else "[0-9]"
        matches = re.findall(before + rf"(0\.{digits}{{{width}}})" + after, text, re.M)
        if len(matches) != 1:
            raise ValueError(f"expected one prefix after {before!r}, got {matches!r}")
        found.append((matches[0], binary))
    if re.findall(r"[0-9]+\.[0-9]+(?=…|\\ldots)", text) != [s for s, _ in found]:
        raise ValueError("unmatched or duplicated prefix")
    return found

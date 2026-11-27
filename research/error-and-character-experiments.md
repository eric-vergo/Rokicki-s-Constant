# Binary tails and character transitions

Authors: Eric Vergo, OpenAI Codex, Claude (Anthropic)

For the first N odd primes let S_N be the binary truncation. The index of the half-open
dyadic bin containing the normalized error 2^N(ρ − S_N) is the integer encoded by the
next k prime bits, for bins of width 2^(-k). Infinitely many zeros and ones exclude
endpoint ambiguities. The starting prime of a bin is the first prime **after** the prefix.

## Consecutive odd primes modulo four

Both primes of each pair lie in the stated half-open interval. A pair crossing the common
boundary is excluded from both rows.

| Prime range | 00 | 01 | 10 | 11 | Total |
|---|---:|---:|---:|---:|---:|
| [0, 1000000) | 16603 | 22572 | 22572 | 16749 | 78496 |
| [1000000, 2000000) | 15299 | 19941 | 19942 | 15252 | 70434 |

The first interval contains 39175 zero bits and 39322 one bits. The two middle error
bins collect the switches. Their combined count of 45144 exceeds the repeat count of 33352.

## Character values modulo five

Here a pair belongs to the interval containing its **first** prime. Skip the prime five,
where the characters vanish. The quadratic character identifies the two classes in each of
{1,4} and {2,3}. The quartic character sends 2 to i and distinguishes all four classes.

| Prime range | Character | Pairs | Observed repeats | Uniform baseline | First-order predicted repeats |
|---|---|---:|---:|---:|---:|
| [0, 1000000) | Quadratic | 78497 | 33819 | 39248.50 | 35311.18 |
| [1000000, 2000000) | Quadratic | 70435 | 30647 | 35217.50 | 31926.91 |
| [0, 1000000) | Quartic | 78497 | 12052 | 19624.25 | 13718.27 |
| [1000000, 2000000) | Quartic | 70435 | 11007 | 17608.75 | 12672.86 |

The predicted correction has the observed sign for both characters in both intervals. Its
magnitude falls short in all four comparisons. The script sums the residue-pair coefficients
in the Main Conjecture over the preimages of the requested character labels. For the sum of
the diagonal entries this gives a correction to the uniform share of −1/4 times
log(log x)/log x for the quadratic character and −3/8 times that factor for the quartic
character. For a finite interval the script averages the factor over starting primes and
normalizes to the observed pair count. The printed prediction omits the next term involving
1/log x. In particular, quartic off-diagonal entries share a first-order prediction even
though the ordered pairs have distinct observed counts. [Lemke Oliver and Soundararajan, Main Conjecture](https://arxiv.org/pdf/1603.03720)

## Certified approximations

With 400 primes including two, the 399-bit interval certifies 119 truncated decimal places.
At 200000 binary digits, the exact common continued-fraction prefix of the two endpoints
contains 58330 partial quotients including the initial zero. The largest of the 58329 positive
partial quotients is 114099, at index 37317. These are finite statements. A transcendence
criterion based on rational approximations requires an infinite family with a proved exponent.

Doubling the certificate to 400000 prime bits, ending at the prime 5800139, gives **116441 certified partial quotients** indexed from zero. The largest is a₉₉₃₈₉ = 849868. An independent segmented sieve reproduced the binary enclosure. The two endpoints lie strictly inside the continued-fraction cylinder of the reported prefix, and their next complete quotients have integer parts 3 and 2. Thus the interval straddles a boundary for the next digit. [Independent checker](check-cf.py)

For the convergent denominators qₖ > 1, the table counts indices k through 116439 with qₖ₊₁ > qₖ^(1+ε). The comparisons use integer powers. The first 58330 partial quotients match the smaller certificate exactly.

| ε | Count | Last index k |
|---|---:|---:|
| 1/2 | 2 | 4 |
| 1/4 | 2 | 4 |
| 1/10 | 13 | 27 |
| 1/20 | 25 | 59 |
| 1/100 | 86 | 552 |

For 58329 ≤ k ≤ 116439, even the threshold ε = 1/5000 is never exceeded. The integer q₅₈₃₂₉ has 100000 binary digits, while 849869⁵⁰⁰⁰ has 98485. The recurrence gives qₖ₊₁/qₖ ≤ aₖ₊₁ + 1 ≤ 849869 throughout the range. All these bounds concern a finite set of convergents.

This also gives a finite bound for **every** fraction in the denominator interval. For every integer A and every positive integer Q with q₅₈₃₂₉ ≤ Q < q₁₁₆₄₄₀,

```
|ρ − A/Q| > Q^(−2−1/5000).
```

The lower and upper cutoff denominators have 100000 and 199999 binary digits, respectively. To check the deduction, choose k with qₖ ≤ Q < qₖ₊₁. Successive convergents form an integer basis because their determinant has absolute value one. Write (A,Q) = u(pₖ,qₖ) + v(pₖ₊₁,qₖ₊₁). If v ≠ 0 then u and v have opposite signs by the bounds on Q. The convergent errors qₖρ−pₖ and qₖ₊₁ρ−pₖ₊₁ also have opposite signs. Thus |Qρ−A| ≥ |qₖρ−pₖ|, including the case v = 0. The next complete quotient lies between aₖ₊₁ and aₖ₊₁+1, giving |qₖρ−pₖ| > 1/(qₖ₊₁+qₖ). Finally qₖ₊₁+qₖ ≤ 849870 qₖ and 849870⁵⁰⁰⁰ < q₅₈₃₂₉. Dividing by Q proves the bound. Lean checks the denominator-by-denominator deduction for any pair in its open cylinder and any integers satisfying the growth test. The 400000-bit prefix and its list of convergents were checked independently in Python. The upper cutoff is essential. [Lean proof](../RokickiConstant/General/ContinuedFractionBounds.lean)

A smaller instance is kernel-checked from the prime definitions through the final inequality. The first 26 odd primes give the integer 47003057 in base two. The interval between 47003057/2²⁶ and 47003058/2²⁶ lies in the cylinders of the two successive pairs 173/247, 526/751 and 526/751, 1225/1749. For each pair with denominators q,s one has q+s ≤ 5q and 5³ ≤ q. Therefore every integer A and every denominator 247 ≤ Q < 1749 satisfy |ρ−A/Q| > Q^(−7/3).

## Reproduction

Run from the research worktree. The continued-fraction program writes regenerable data in the
specified cache directory.

```sh
python3 -B scripts/rho.py 400 60 --json
python3 -B scripts/consecutive_primes.py errors --bits 2 --whole --range 0:1000000 --range 1000000:2000000
python3 -B scripts/consecutive_primes.py transitions --mod 5 --classes quadratic --range 0:1000000 --range 1000000:2000000
python3 -B scripts/consecutive_primes.py transitions --mod 5 --classes quartic --range 0:1000000 --range 1000000:2000000
python3 -B scripts/transcendence_evidence.py cf --N 200000 --jobs 1 --cache .lake/research-numerics
python3 -B scripts/transcendence_evidence.py cf --N 400000 --jobs 1 --cache .lake/research-numerics
python3 -B research/check-cf.py 400000 .lake/research-numerics/rho_cf_N400000.txt --exclude 58329 5000
python3 -B -m unittest discover -s tests
```

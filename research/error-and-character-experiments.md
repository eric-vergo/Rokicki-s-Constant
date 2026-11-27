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

## Reproduction

Run from the research worktree. The continued-fraction program writes regenerable data in the
specified cache directory.

```sh
python3 -B scripts/rho.py 400 60 --json
python3 -B scripts/consecutive_primes.py errors --bits 2 --whole --range 0:1000000 --range 1000000:2000000
python3 -B scripts/consecutive_primes.py transitions --mod 5 --classes quadratic --range 0:1000000 --range 1000000:2000000
python3 -B scripts/consecutive_primes.py transitions --mod 5 --classes quartic --range 0:1000000 --range 1000000:2000000
python3 -B scripts/transcendence_evidence.py cf --N 200000 --jobs 1 --cache .lake/research-numerics
python3 -B -m unittest discover -s tests
```

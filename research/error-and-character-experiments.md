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

Here a pair belongs to the interval containing its **first** prime. The prime two is
included and the prime five is skipped, so the pair (3, 7) has residues (3, 2). The
quadratic character identifies the two classes in each of {1,4} and {2,3}. The quartic
character sends 2 to i, hence 4 to −1 and 3 to −i, and distinguishes all four classes. A
*repeat* is a pair with equal labels.

Every prediction below is a heuristic. The Main Conjecture of Lemke Oliver and
Soundararajan states that the number of consecutive primes p ≤ x with residues (a, b)
modulo 5 is li(x)/16 · (1 + c₁ log(log x)/log x + c₂/log x + O((log x)^(−7/4))). The
first coefficient is c₁ = −3/2 on the diagonal and 1/2 off it. Their more refined integral
(2.16) does not expand in 1/log y. It sums the geometric series over prime gaps exactly and
uses the main terms of Proposition 2.1 for the sums of Hardy–Littlewood singular series.
Neither the asymptotic formula nor the integral is a theorem.
[Lemke Oliver and Soundararajan, arXiv:1603.03720](https://arxiv.org/pdf/1603.03720)

### The second-order constants

The script derives c₂ for every pair of units from Proposition 2.1 and equation (2.20) of
the arXiv version. The inputs are L(0, χ) and L(1, χ), which are exact finite sums, and the
Euler products A₅,χ over the primes up to 2²⁰ with a correction for the tail. Moving the
cutoff to 2²² changes no constant by more than 2·10⁻¹⁰. The values agree to within 4·10⁻¹⁵
with every closed form printed in the paper: the constants for q = 3, 4, 8 and 12, the
q = 5 formula with either complex character, the diagonal formula and the symmetric sum
(1.2). Rows are
the residue of p and columns the residue of the next prime.

| c₂(5; (a, b)) | b = 1 | b = 2 | b = 3 | b = 4 |
|---|---:|---:|---:|---:|
| a = 1 | −0.342659 | 1.760602 | 2.282043 | −3.699986 |
| a = 2 | −1.532163 | −0.342659 | −0.407221 | 2.282043 |
| a = 3 | −2.053604 | 0.635660 | −0.342659 | 1.760602 |
| a = 4 | 3.928426 | −2.053604 | −1.532163 | −0.342659 |

The matrix satisfies c₂(a, b) = c₂(−b, −a), and its sixteen entries sum to zero. A label
aggregates the residues mapping to it. Its second-order contribution to a word's share is the sum of c₂ over the
residue pairs giving that word, divided by 16. Both quadratic repeats have c₂ share −0.028555, and both
quadratic switches have +0.028555. Their signed combination is −log(2π/5)/2, the constant
of the paper's conjecture on products of consecutive quadratic characters. The quartic
shares are the matrix entries divided by 16. The first-order term gives all twelve quartic
switches one common prediction. The c₂ term separates them, and only the symmetry pairs
(a, b) and (−b, −a) remain tied.

### Two intervals of one million

The columns use four models.

* **First order** is the existing normalized prediction N · (share + c₁ share · m₂). Here N
  is the observed pair count and m₂ is the mean of log(log p)/log p over the first primes.
* **With c₂** adds N · c₂ share · m₁, where m₁ is the mean of 1/log p. This uses the
  conjectured density at each starting prime. Normalizing to N is consistent because the c₁
  and c₂ shares each sum to zero over all words.
* **Asymptotic** evaluates the Main Conjecture at both cutoffs and subtracts, without
  normalization. Disjoint intervals therefore add up exactly.
* **Refined** integrates (2.16) over the interval. The integrand is undefined below
  e^(5/4) ≈ 3.5, so below 100 the script uses the uniform term instead. That part contributes
  about two pairs per residue pair.

| Prime range | Character | Pairs | Observed repeats | Uniform | First order | With c₂ | Asymptotic c₁ | Asymptotic c₁+c₂ | Refined (2.16) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [0, 1000000) | Quadratic | 78497 | 33819 | 39248.50 | 35311.18 | 34955.12 | 35577.76 | 35252.74 | 34883.19 |
| [1000000, 2000000) | Quadratic | 70435 | 30647 | 35217.50 | 31926.91 | 31643.56 | 32079.90 | 31818.20 | 31508.82 |
| [0, 1000000) | Quartic | 78497 | 12052 | 19624.25 | 13718.27 | 13184.18 | 14052.87 | 13565.33 | 12621.57 |
| [1000000, 2000000) | Quartic | 70435 | 11007 | 17608.75 | 12672.86 | 12247.84 | 12906.20 | 12513.66 | 11787.50 |

All five predictions undercut the uniform baseline, in the observed direction, and all
overpredict the repeats. The c₂ term moves each prediction toward the data. The refined
integral comes closest, with signed errors (observed minus predicted) of −1064 and −862
for the quadratic character and −570 and −781 for the quartic one. The normalized and the
asymptotic c₁+c₂ columns differ by 175 to 381. These differences are of the size of the
terms that both models neglect, and they also include the normalization to the observed
count.

For the individual quartic words, the sign of c₂ matches the direction in which the
observed count departs from the first-order prediction for 11 of the 12 switches in both
intervals. The exception is the word (i, −i), the residues (2, 3). Adding c₂ to the
asymptotic formula brings 14 of the 16 words closer to the data on the first interval and
15 of 16 on the second. The root-mean-square error over the 16 words falls from 917 at first
order to 303 with c₂ and to 231 for the refined integral on the first interval. On the
second it falls from 730 to 242 and 173.

### All primes below one billion

These counts cover the 50847533 pairs whose first prime is below 10⁹. The script's segmented
sieve and an independent NumPy sieve give the same sixteen counts. Rounded to the published
precision, they reproduce the paper's ten "Actual" entries for q = 5 at x = 10⁹. The paper
prints one pair from each symmetry orbit. The model gives equal predictions to (a, b) and
(−b, −a). The sieve counts each orientation independently.
The published entries carry four significant digits, so each is uncertain by ±500.

The script's integral (2.16) follows the description on p. 15, and its output agrees with
all twenty published refined q = 5 entries to within half a unit of the last printed digit.
That covers x = 10⁹ and x = 10¹², with a largest deviation of 0.48 units. Over the 72
refined entries of the paper's tables for q = 3, 4, 5, 8 and 12, it matches 69. The three
exceptions are off by one in the last digit. The value of π(10⁹; 12, (1, 1)) is
2364998.3, and the printed 2.364·10⁶ needs at most 2364500. The value of
π(10¹²; 12, (5, 5)) is 1862794927, and the printed 1.862·10⁹ needs at most 1862500000. The
value of π(10¹⁰; 8, (1, 3)) is 30815424, and the printed 3.081·10⁷ needs at most 30815000.
The paper's own q = 12 diagonal entries differ between (1, 1) and (5, 5), while this
integrand gives them equal values. The source of these three last-digit differences remains unresolved.

| Pair | Quartic word | Actual | Published (2.16) | Script (2.16) | Asymptotic c₁ | Asymptotic c₁+c₂ |
|---|---|---:|---:|---:|---:|---:|
| (1, 1) | (1, 1) | 2328414 | 2.354·10⁶ | 2354004.6 | 2480776.2 | 2428226.8 |
| (4, 4) | (−1, −1) | 2328896 | 2.354·10⁶ | 2354004.6 | 2480776.2 | 2428226.8 |
| (2, 2) | (i, i) | 2227957 | 2.337·10⁶ | 2337087.0 | 2480776.2 | 2428226.8 |
| (3, 3) | (−i, −i) | 2229686 | 2.337·10⁶ | 2337087.0 | 2480776.2 | 2428226.8 |
| (1, 2) | (1, i) | 3842263 | 3.774·10⁶ | 3773742.7 | 3410510.8 | 3680513.1 |
| (3, 4) | (−i, −1) | 3840531 | 3.774·10⁶ | 3773742.7 | 3410510.8 | 3680513.1 |
| (1, 3) | (1, −i) | 3795751 | 3.835·10⁶ | 3834673.8 | 3410510.8 | 3760480.2 |
| (2, 4) | (i, −1) | 3796948 | 3.835·10⁶ | 3834673.8 | 3410510.8 | 3760480.2 |
| (1, 4) | (1, −1) | 2744958 | 2.750·10⁶ | 2749887.4 | 3410510.8 | 2843088.6 |
| (2, 1) | (i, 1) | 3243702 | 3.149·10⁶ | 3149472.6 | 3410510.8 | 3175541.5 |
| (4, 3) | (−1, −i) | 3243354 | 3.149·10⁶ | 3149472.6 | 3410510.8 | 3175541.5 |
| (2, 3) | (i, −i) | 3443708 | 3.391·10⁶ | 3391075.1 | 3410510.8 | 3348060.2 |
| (3, 1) | (−i, 1) | 3046813 | 3.033·10⁶ | 3033225.8 | 3410510.8 | 3095574.4 |
| (4, 2) | (−1, i) | 3046626 | 3.033·10⁶ | 3033225.8 | 3410510.8 | 3095574.4 |
| (3, 2) | (−i, i) | 3595469 | 3.568·10⁶ | 3568253.0 | 3410510.8 | 3507994.4 |
| (4, 1) | (−1, 1) | 4092457 | 4.176·10⁶ | 4175605.5 | 3410510.8 | 4012966.1 |

Across all sixteen residue pairs the root-mean-square count errors are 362810 at first
order, 111933 with c₂ and 63899 with the refined integral. Each error compares the
asymptotic or integral count directly with the exact count, with equal weight per pair.

The observed counts are close to symmetric. Within the six symmetry orbits of two pairs the
counts differ by 187 to 1732. That is at most 0.05 percent, and far below √x ≈ 31623, the
scale of the error the symmetry conjecture allows. For the four self-symmetric pairs, every
model prints a single value. The diagonal pair (2, 2) is the lowest count, 109130 below its
refined prediction. The diagonal formula gives every repeat the same c₂, so the differences
among the diagonal counts lie beyond the second-order terms.

| Character | Repeats | Actual | Published (2.16) aggregate | Script (2.16) | First order | With c₂ | Asymptotic c₁ | Asymptotic c₁+c₂ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Quadratic | (+1, +1) | 11494725 | 11634000 ± 2000 | 11633502.1 | 11747584.2 | 11673507.2 | 11782574.1 | 11712508.2 |
| Quadratic | (−1, −1) | 11496820 | 11633000 ± 2000 | 11633502.1 | 11747584.2 | 11673507.2 | 11782574.1 | 11712508.2 |
| Quadratic | both | 22991545 | 23267000 ± 4000 | 23267004.3 | 23495168.4 | 23347014.3 | 23565148.2 | 23425016.4 |
| Quartic | all four | 9114953 | 9382000 ± 2000 | 9382183.2 | 9818986.1 | 9596755.0 | 9923104.9 | 9712907.2 |

Each published aggregate is the sum of the rounded entries, and the bound adds their
rounding errors. The two quadratic repeat aggregates differ by 1000 only through rounding.
The integral itself gives them equal values, as the symmetric sum (1.2) also does for c₂.
Measured from the uniform count N/2, the quadratic repeats fall short by 2432221.5. The
asymptotic formula recovers 76 percent of this deficit at first order and 82 percent with
c₂. The refined integral recovers 89 percent. For the quartic repeats the deficit is
3596930.25, and the same three models recover 78, 83 and 93 percent. The data also change
order inside the switches. The pair (1, 2) exceeds (1, 3) at 10⁹, although c₂ and the
integral rank them the other way. The paper's own counts at 10¹² put (1, 3) above (1, 2), in
the order of c₂.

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
python3 -B scripts/consecutive_primes.py predict --mod 5 --at 10^9 --at 10^12
python3 -B scripts/consecutive_primes.py transitions --mod 5 --classes quadratic --range 0:10^9
python3 -B scripts/transcendence_evidence.py cf --N 200000 --jobs 1 --cache .lake/research-numerics
python3 -B scripts/transcendence_evidence.py cf --N 400000 --jobs 1 --cache .lake/research-numerics
python3 -B research/check-cf.py 400000 .lake/research-numerics/rho_cf_N400000.txt --exclude 58329 5000
python3 -B -m unittest discover -s tests
```

## What a finite sample of normalized errors retains

Write Eⱼ = {2ʲρ}, with E₀ = ρ, and let Mₙ be the mean of E₀ through Eₙ₋₁ for n ≥ 1. If Cₙ is the number of ones in the first n digits and Pₙ = ⌊2ⁿρ⌋, then

    n Mₙ = Cₙ + Eₙ − ρ = (2ⁿ−1)ρ + Cₙ − Pₙ.

Indeed 2Eⱼ = dⱼ₊₁ + Eⱼ₊₁. Summing gives the first equality. The prime prefix therefore recovers ρ from its finite mean, and ℚ(Mₙ) = ℚ(ρ) for every n. Although Mₙ tends to 1/2, every finite Mₙ is irrational. Lean checks the exact identity and the equality of fields. [Finite error means](../RokickiConstant/General/FiniteErrorSample.lean) · [Mean limit](../RokickiConstantPNT/Errors.lean)

For the 78497 odd primes below one million, Cₙ = 39322. Trial division gives the next 32 bits as the integer 2491261320 and the first 32 bits as 3008195686. Substitution into the first equality puts Mₙ strictly between 168886187078945/337142047834112 and 168886187078947/337142047834112.

The star discrepancy Dₙ is the supremum, for 0 ≤ t ≤ 1, of the absolute difference between the fraction of sampled errors in [0,t) and the interval length t. At t = 1/2 the exact difference is |Cₙ/n−1/2|. Consequently for every A > 1/2, Dₙ is not O(1/(√n (log n)ᴬ)). The same lower-bound obstruction holds for |Mₙ−1/2| since |nMₙ−Cₙ| < 1. Lean derives both bounds from the oscillation of the prime digits. Whether Dₙ tends to zero remains open. [Finite discrepancy and oscillation bounds](../RokickiConstant/General/FiniteErrorSample.lean)

Littlewood's two-sided prime-race estimate gives a stronger conclusion on paper. Along some sequences of prime cutoffs x, the difference π(x;4,3)−π(x;4,1) exceeds a positive constant times √x·log log log x/log x, and along others its negative does. With n odd primes up to x, this difference is 2Cₙ−n. Since n ∼ x/log x and |Eₙ−ρ| < 1, the mean Mₙ crosses 1/2 infinitely often, with deviations of both signs of size at least a constant times log log log n/√(n log n). The star discrepancy has at least this size along a subsequence. This uses a classical input beyond the checked one-sided-in-magnitude Lean estimate. The exact prime-race theorem is stated in the introduction to Deléglise, Dusart and Roblot's computation. [Primary computational paper and statement of the classical input](https://math.univ-lyon1.fr/~roblot/resources/pikl.pdf)

The first finite mean below 1/2 occurs at n = 2942, after the odd prime 26833. It is approximately 0.49996737284. A finite certificate needs only the next three bits at each prefix. Before that index, the lead 2Cₙ−n is at least two except for twenty prefixes with lead one and four with lead zero. In the former cases the next three bits form an integer at least two. In the latter cases the indices are 2, 6, 12 and 88 and the three-bit integers are 6, 6, 6 and 7. The first three bits of ρ form the integer five. The telescoping identity and strict binary tail bounds put every one of those means above 1/2. At n = 2942 the lead is zero and the next bits are 100, so the mean is below 1/2. The first lead of −1 occurs three primes later at 26861. Lean checks the ordered prime digits by trial division and proves both strict inequalities for the actual real means. [First-crossing proof](FirstMeanCrossing.lean)

There is also an exact arithmetic statement about Dₙ. It holds for the doubling orbit of any irrational x in (0,1). Sort the n points {2ʲx} as t₁ < ⋯ < tₙ. They are distinct because equality of two orbit points would make a nonzero integer multiple of x integral. Between successive points the empirical distribution is constant. Hence Dₙ is the maximum of the 2n numbers i/n−tᵢ and tᵢ−(i−1)/n. Each is a rational constant plus a signed power of two times x. The 2n slopes are distinct, so two candidates cannot tie at an irrational x. In particular ℚ(Dₙ) = ℚ(x). Lean verifies the finite maximum formula and the equality of fields, hence every finite Dₙ is irrational and is transcendental exactly when ρ is. The argument above also gives uniqueness of the winning signed candidate on paper. [Finite discrepancy proof](../RokickiConstant/General/FiniteErrorSample.lean)

For a hand check take n = 3. The prefix 10110 gives 2/3 < ρ < 3/4. On this interval the three errors in increasing order are 2ρ−1, ρ and 4ρ−2. Comparing the six candidates gives D₃ = 2ρ−1 exactly. Their mean is (7ρ−3)/3.

To identify the winning candidate using finitely many digits, enclose each tail in its dyadic interval of width 2⁻ᵏ. Sort the integer prefixes and compare the rational endpoint bounds on all 2n candidates. Increasing k eventually separates the distinct tails and the unique maximum. For n = 78497 and k = 48, the winning point has zero-based index 8159 and sorted rank 7439, with first prime 83617 and 48-bit prefix 39867080681915. Thus Dₙ = E₈₁₅₉ − 7438/78497 and 0.04688110929744 < Dₙ < 0.04688110929745. The gap between its lower bound and every competing upper bound exceeds 0.00000866. These figures come from a finite sieve and integer comparisons.

The exact calculation below one billion gives n = 50847533. The point starting at prime 403012517 has zero-based index 21488264 and rank 5645904 in increasing order. The winning difference is E₂₁₄₈₈₂₆₄ − 5645903/50847533. Its 64-bit enclosure gives Dₙ = 0.03070520711034318 rounded to 17 decimal places. The index and rank specify an exact expression involving ρ. The displayed decimal is a finite approximation.

```sh
python3 -B scripts/error_discrepancy.py --first-mean-below-half --limit 3000
python3 -B scripts/error_discrepancy.py --primes 3
python3 -B scripts/error_discrepancy.py --cutoff 1000000 --bits 48
python3 -B scripts/error_discrepancy.py --cutoff 1000000000 --bits 64 --histogram 8 --json
```

## The first open word-frequency question

Among the N = 50847533 starting odd primes below one billion, the two-digit counts in binary order are 11413177, 14010314, 14010314 and 11413728. In particular the observed frequency of 11 is approximately 0.224469651. All successors are included, even when they cross the cutoff. The eight-bit histogram above gives each pair count by summing its 64 extensions.

One unknown frequency determines all four possible limits. Write U for the number of ones among digits d₁ through dₙ, B for the number of 11 pairs starting there, and e = d₁ − dₙ₊₁. In the order 00, 01, 10, 11 the counts are

    N − 2U + B + e,    U − B − e,    U − B,    B.

The number of 10 pairs minus the number of 01 pairs telescopes to e. The two pairs beginning with one sum to U. Since U/N tends to 1/2, proving B/N → 1/4 would give frequency 1/4 for all four pairs. Equivalently, it suffices to prove that half of the adjacent prime gaps are 2 modulo 4. This would settle the length-two case of normality. The limiting frequency remains open. [Prime digit density](../RokickiConstantPNT/DigitDensity.lean) · [Published bounds and the mixed-word count](transcendence.md#how-many-mixed-words-can-be-proved-to-occur)

### Absolute odd-prime index of a run boundary

Run `python3 scripts/consecutive_primes.py runs --start-index-mod 2 --range 0:1000000 --range 1000000:2000000 --json`. Each cell gives the longest maximal run and its earliest start index (m) in that height range. Odd primes start at index zero for 3. In one-based numbering the start is (m+1). For length (L), the preceding opposite digit has index (m-1), and the next opposite digit has index (m+L). The JSON records both adjacent primes. A run belongs to the interval containing its first prime and is followed past the upper endpoint until its next change. The initial run has no preceding digit and is excluded from phase records.

| Prime heights | Odd primes | even index, bit 0 | even index, bit 1 | odd index, bit 0 | odd index, bit 1 |
|---|---:|---:|---:|---:|---:|
| [0, 1000000) | 78497 | 10 at 31796 | 10 at 59312 | 11 at 61455 | 13 at 21353 |
| [1000000, 2000000) | 70435 | 11 at 138070 | 10 at 87350 | 11 at 116381 | 10 at 131491 |

Residue 1 modulo 4 gives bit 0 and residue 3 gives bit 1. For a small hand check, the two primes 7 and 11 form a run of ones at (m=2), between 5 and 13. The records witness finite lengths in both phases. Unbounded lengths at arbitrarily late genuine boundaries in two distinct phases remain a separate hypothesis. Under binary normality, among all positions in a fixed index class the predicted proportion beginning with a change into a specified bit and at least (L≥1) copies is (2^{-(L+1)}). Allowing either bit doubles the proportion. Requiring exactly (L) halves it.

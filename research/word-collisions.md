# Binary normality from equal prime words

Authors: Eric Vergo, OpenAI Codex.

At sample size $N=2^j$, take the first $N$ odd primes as starts and read
$j$ consecutive residues modulo four from each. Include the next $j-1$
odd primes to complete the final words. Count ordered pairs of equal
words, including each start paired with itself.

**If the pair count is $N^{1+o(1)}$, then ρ is normal in base two.**
This is an open arithmetic premise. The implication for the actual digits
is [proved in Lean](DyadicCollision.lean#L65-L68). The result takes no
independence assumption about overlapping prime samples.

## What the statistic measures

For a binary stream $d$, let $C_w(N)$ count occurrences of $w$ at all starts
$0≤m<N$, with positions $m,\ldots,m+K-1$ for a length-$K$ word. Set
$$
 D_K(N)=2^K\sum_{w\in\{0,1\}^K}(C_w(N)/N)^2.
$$
The probability tensor has one binary index per position and entries
$C_w/N$. Its squared Frobenius norm is the chance that two starts selected
independently with replacement give the same word. Multiplying by $2^K$
compares that probability with the uniform one. For $N>0$, $D_K-1$ is
$2^K$ times the squared Frobenius distance to the uniform tensor.
At $N=2^j,K=j$ the value $D_j=\sum C_w^2/N$ is the **average multiplicity
seen from a start**. The start itself always contributes one. Averaging
over occupied words instead would give $N/\#\{w:C_w>0\}$.

Matrix rank alone misses this question. Uniform pairs give a rank-one
matrix, as do constant zeros. The periodic word 0011 has balanced bits
and exactly uniform pairs in every whole number of cycles, yet only the
four triples 001, 011, 110, 100 occur. Its limiting pair ratio is one
and its triple ratio is two. The periodic word 000111 has balanced bits
and pair counts $(2,1,1,2)$ per cycle, giving full matrix rank. Thus
nonnormality forces neither a particular pair rank nor a pair bias.
The statistic here uses the norm, independently of tensor cost certificates.

## What a single biased word forces

Suppose a word of length $L>0$ has absolute frequency deviation at least
$δ$ from $2^{-L}$, where $0<δ≤1$. For each positive integer $M$ with
$4LM≤δN$, the [finite inequality](WordCollision.lean#L62-L99) is
$$
 D_{ML}(N)≥\exp(δ^2 M/16).
$$
For each start let $F$ sum the $M$ centered occurrence indicators at shifts
$0,L,\ldots,(M-1)L$. Each shift changes a count by at most twice the shift.
Consequently $|\mathbb E_{\rm obs} F|≥Mδ/2$. Choose $t=±δ/8$ with the sign
of this mean. Jensen gives $\mathbb E_{\rm obs} e^{tF}≥e^{4t^2 M}$.
Under uniform counting the chunks are independent. For one centered indicator
$Y$, $|Y|≤1$ and $\mathbb E Y=0$, so $\mathbb E e^{2tY}≤1+4t^2≤e^{4t^2}$
by the quadratic exponential remainder on $[-1,1]$. Cauchy–Schwarz gives
$$
 (\mathbb E_{\rm obs}e^{tF})^2 ≤ D_{ML}(N)\,\mathbb E_{\rm unif} e^{2tF}
 ≤ D_{ML}(N) e^{4t^2 M}.
$$
Only the uniform reference law used independence.
[Shift and exponential-moment bounds](GapWordNormality.lean#L260-L301).

If the stream is nonnormal, one fixed bias occurs for infinitely many $N$.
Splitting each word into its two extensions gives $D_{K+1}≥D_K$ from
$2(x^2+y^2)≥(x+y)^2$. For $L≤K≤δN/4$ round down to the multiple
$M L$ with $M=\lfloor K/L\rfloor≥K/(2L)$. For $K>δN/4$ use the
self-pair bound $D_K≥2^K/N$. Thus **there are $c>0$ and $K_0$ and
infinitely many $N$ such that all $K≥K_0$ simultaneously satisfy
$D_K(N)≥e^{cK}$**. One can take $c=\min((\log 2)/2,δ^2/(32L))$.
[Proof with quantifiers](CollisionDiagonal.lean#L77-L106).

Three consequences distinguish the choices of length.

1. Normality is equivalent to the following sparse fixed-length condition.
   For every $c>0$ and $K_0$ some fixed $K≥K_0$ has $D_K(N)≤e^{cK}$ for
   all sufficiently large $N$. Normality gives $D_K\to1$ for each fixed
   $K$. The simultaneous lower bound proves the reverse direction.
2. Normality is also equivalent to the existence of **some** growing length
   $k(N)\to\infty$ with $\log D_{k(N)}(N)=o(k(N))$. Under normality
   choose the largest $K≤N$ with $D_K(N)≤2$. It eventually exceeds any
   fixed threshold. In the other direction a single successful choice
   suffices. Self-pairs require $k(N)≤(1+o(1))\log_2 N$ for success.
   [Both equivalences](CollisionDiagonal.lean#L108-L168).
3. At length $j$ one can restrict the samples to $N=2^j$.
   For an arbitrary positive $n$ choose $j=\lfloor\log_2 n\rfloor+1$.
   Enlarging the sample to $2^j≤2n$ can only increase each count, giving
   $D_j(n)≤4D_j(2^j)$. Thus $\log D_j(2^j)=o(j)$ gives a successful
   growing length for every sample size. [Dyadic proof](DyadicCollision.lean).

A prescribed logarithmic length is **only sufficient**. Start with any normal
stream. For $N_j=4^j$ replace the final $\lfloor N_j/j\rfloor$ bits of its
length-$N_j$ prefix with zeros for $j≥2$. Up to $N\in[4^{j-1},4^j]$ there
are at most $\sum_{i≤j}4^i/i=O(4^j/j)$ edits, by splitting at $j/2$.
The edit density is zero. A fixed length-$L$ word changes at at most $L$
starts per edited digit through $N+L$, preserving normality. But at
$N_j$ there are at least $N_j/(2j)$ starts of $2j$ zeros eventually.
Thus $D_{2j}(N_j)≥N_j/(4j^2)$ and the logarithmic rate along these
samples tends to $\log 2$. This counterexample is a mathematical deduction.

For the original prime stream, normality is also equivalent to uniformity
of the folded errors $2\min(E_n,1-E_n)$ with $E_n=\{2^nρ\}$, and to
normality of the indicator of prime gaps congruent to two modulo four.
[Folded tails](FoldedErrorNormality.lean#L136-L139) ·
[Gap words](GapWordNormality.lean#L439-L448).

## The missing estimate on pairs of prime blocks

Let $R_j(h)$ count starts $0≤m<N-h$ where the $j$ consecutive odd primes
at index $m$ and those at $m+h$ have matching residues coordinate by
coordinate modulo four. Then
$$
 \sum_w C_w^2=N+2\sum_{h=1}^{N-1}R_j(h).
$$
The overlapping lags $1≤h<j$ contribute at most $N(j-1)$. It would
therefore suffice to prove $\sum_{j≤h<N} R_j(h)≤N^{1+o(1)}$ at $N=2^j$.
Equivalently, the average count per nonoverlapping lag may grow
subpolynomially. Even $N^{o(1)}$ exceptional lags with trivial bounds
are affordable if the rest meet the average target. This asks for a
second moment, without uniform asymptotics for individual words.

The [one-digit mean](../RokickiConstantPNT/DigitDensity.lean) controls only
one coordinate. [Runs and the discrepancy estimates](transcendence.md)
give existence or exclude particular repetitions. They do not give this
average upper bound on matches at separated starts. The [Lemke Oliver–
Soundararajan Main Conjecture](https://arxiv.org/pdf/1603.03720#page=2)
predicts uniform limiting frequencies for fixed words, enough for
normality directly. Fixed-length limits alone do not imply the dyadic
estimate, as the edited stream demonstrates. Even the limiting pair
frequency for the actual digits remains open in the checked results.

## Counts and reproduction

For the disjoint ranges below, the first prime determines membership in
the half-open range. Read all successors, including those above the
upper endpoint. A residue of one corresponds to bit zero and three to
bit one. The four pair counts are exact. Ratios are rounded.

| First prime | Starts | 00 | 01 | 10 | 11 | $D_2$ | $D_3$ | $D_4$ | $D_8$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [0, 10⁶) | 78497 | 16603 | 22572 | 22572 | 16750 | 1.022570 | 1.045915 | 1.069996 | 1.177920 |
| [10⁶, 2·10⁶) | 70435 | 15299 | 19942 | 19942 | 15252 | 1.017559 | 1.035532 | 1.054290 | 1.137929 |
| [2·10⁶, 4·10⁶) | 134213 | 29161 | 37925 | 37926 | 29201 | 1.016980 | 1.034447 | 1.052549 | 1.129145 |
| [4·10⁶, 8·10⁶) | 256631 | 56047 | 72210 | 72210 | 56164 | 1.015752 | 1.031945 | 1.048719 | 1.120472 |

Run the following for each length 2, 3, 4 and 8. Sum the squares of the
`observed` counts in each range and multiply by $2^K/N^2$.

```sh
python3 scripts/consecutive_primes.py words --length 2 --range 0:1000000 \
  --range 1000000:2000000 --range 2000000:4000000 --range 4000000:8000000 --json
```

The dyadic samples below are nested prefixes, distinct from the disjoint
ranges. The logarithm in the last column is natural.

| $j$ | $N$ | Occupied words | $\sum C_w^2$ | $D_j(N)$ | $\log(D_j)/j$ |
|---:|---:|---:|---:|---:|---:|
| 4 | 16 | 9 | 32 | 2.000000 | 0.173287 |
| 8 | 256 | 129 | 700 | 2.734375 | 0.125738 |
| 12 | 4096 | 2246 | 10392 | 2.537109 | 0.077585 |
| 16 | 65536 | 36881 | 159006 | 2.426239 | 0.055396 |
| 18 | 262144 | 149686 | 623500 | 2.378464 | 0.048136 |
| 20 | 1048576 | 601419 | 2480496 | 2.365585 | 0.043051 |

```sh
python3 scripts/error_discrepancy.py --primes 1048576 --coarse-bits 20 --histogram 20 --json |
  python3 -c 'import json,sys; h=json.load(sys.stdin)["histogram"]; print(sum(h), sum(x>0 for x in h), sum(x*x for x in h))'
bash research/check-word-collision.sh
```

An independent Eratosthenes sieve and direct word slicing reproduced every
bin in both tables. These finite samples give no limiting estimate.

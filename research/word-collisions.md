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
$4LM≤δN$, the [finite inequality](WordCollision.lean#L64-L110) is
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
[Shift and exponential-moment bounds](GapWordNormality.lean#L250-L307).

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
[Gap words](GapWordNormality.lean#L443-L451).

## A weaker test using exceptional starts

Write $H(K,N,T)=\sum_{C_w>T} C_w$. This counts **starts**, so a word
occurring a thousand times contributes a thousand when above threshold.
Counting the word types alone would always give fewer than $N/T$ when
$T>0$ and any such type exists. An all-zero stream has only one occupied
type and every start belongs to it.

At $N=2^j$ a weaker sufficient condition for binary normality of ρ is
$$
  \text{for every }ε>0,\qquad H(j,N,N^ε)=o(N).
$$
This is an [open prime estimate with a proved implication](TypicalMultiplicity.lean#L165-L167).
Here $N^ε=e^{cj}$ for $c=ε\log 2$. To pass to all $n$, take
$j=\lfloor\log_2 n\rfloor+1$. Then $n≤N≤2n$ and
$n e^{cj}/2^j≥e^{cj/2}$ eventually for each $c>0$. Every start above
the first threshold at $n$ remains above the second at $N$, since
counts increase. Thus the exceptional fraction at $n$ is at most twice
the dyadic fraction with rate $c/2$.
[Interpolation proof](TypicalMultiplicity.lean#L123-L153).

For **some** $k(N)\to\infty$, the test
$$
  \forall c>0,\qquad
  H(k(N),N,N e^{c k(N)}/2^{k(N)})=o(N)
$$
is [equivalent to normality](TypicalMultiplicity.lean#L155-L162).
The length function is chosen once for all rates. Under normality
take the bounded-collision diagonal above. Markov's inequality bounds
the exceptional fraction by $D_k(N)e^{-ck}$.

For the reverse implication the [finite theorem](WordMultiplicity.lean#L76-L116)
uses the same bias $δ$ and $4LM≤δN$ as before. Suppose also $N>0$,
$δ^2 M≥64$, $K≥ML$ and $0≤T≤N e^{δ^2M/128}/2^K$. Then
$$
  H(K,N,T)≥δN/8.
$$
Indeed $x=tF$ has observed mean at least $δ^2M/16$ and $|x|≤δM/8$.
On low-multiplicity words use $x≤b+e^{x-b}$ for $b=δ^2M/32$.
Their exponential contribution to the mean is at most
$(T 2^K/N)e^{-b+t^2 M}≤1$, since the unused bits do not change the
uniform average. Hence $δ^2 M/16≤b+1+(H/N)δM/8$, giving the bound.
Round down $M=\lfloor K/L\rfloor$ when $4K≤δN$. Otherwise the threshold
falls below one eventually. The [proof](TypicalMultiplicity.lean#L22-L86)
takes $c=\min((\log 2)/4,δ^2/(256L))$.

### What deletion allows

The arbitrary-scale arguments here are mathematical deductions. The tunable test
is unchanged if checked only at $N=2^j$ with some $K_j\to\infty$.
Use the same interpolation with $K_j$ replacing the word length $j$,
taking $k(n)=K_{\lfloor\log_2 n\rfloor+1}$.

At any diverging length $K$, the tail test is equivalent to permitting
deletion of $r=o(N)$ starts, after which the retained counts $C'_w$ satisfy
$$
  2^K\sum_w (C'_w/N)^2 ≤ e^{o(K)}.
$$
For the forward direction take rates $1/i$ with increasing cutoffs
beyond which the exceptional fraction is at most $1/i$, and use the
largest reached index $i$ at each sample. Delete the exceptional starts.
The remaining maximum count is at most $N e^{K/i}/2^K$, giving the bound.
Conversely, types with $C'_w<C_w/2$ account for at most $2r$ original
starts. The other types with $C_w>T$ account for at most
$4\sum_w(C'_w)^2/T$. Taking $T=N e^{cK}/2^K$ proves the test.
At the prescribed dyadic length this permits $N^{1+o(1)}$ ordered pairs
after deletion. Deletion simply omits starts without splicing digits.
For this prescribed dyadic case the [finite comparison](TrimmedCollision.lean#L35-L48),
[choice of a single retained family](TrimmedCollision.lean#L99-L131),
[equivalence and implication for ρ](TrimmedCollision.lean#L133-L140)
are proved in Lean.

No prescribed $k(N)\to\infty$ works for all normal streams, even with
these deletions. In stage $i$ repeat a period made by concatenating
all binary words of length $i$, so $P_i=i2^i$. End each stage at a
power of two $N_i$ chosen so that $N_{i-1}/N_i≤1/i$,
$P_{i+1}/N_i≤1/i$ and $k(N_i)≥i^2$. Truncate the last period as needed.
At fixed length $L≤i$, each internal offset gives exact uniform counts
over a period. Crossing an $i$-word boundary costs at most $(L-1)/i$
in frequency. A partial period and the stage boundary cost at most
$P_i+L$ starts. Thus the frequencies at stage endpoints tend to uniform,
since previous stages have vanishing weight there. At intermediate
samples the previous endpoint already has nearly uniform frequencies
and $(P_i+L)/N_{i-1}\to0$. This proves normality.

Take $c=(\log 2)/4$ and $K=k(N_i)$. If $K>2\log_2 N_i$ the threshold
is below one. Otherwise all but $o(N_i)$ starts read entirely within
the current stage. Each phase of the period then occurs at least
$N_i/(2P_i)$ times eventually, above the threshold since
$\log P_i=o(K)$. The exceptional fraction tends to one at these
endpoints. In particular the prescribed dyadic test has no converse.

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

### Disjoint prime intervals suffice after trimming

Take one family of retained sets $S_j⊆[0,2^j)$ with $|S_j|/2^j→1$.
For every $c>0$, it suffices that eventually
$$
  2\sum_{h=j}^{N-1}\#\{m:m,m+h∈S_j,\;
      p_{m+i}≡p_{m+h+i}\pmod4\text{ for }0≤i<j\}
   ≤ N e^{cj},\qquad N=2^j,
$$
where $p_0=3$. The left side counts ordered matches of disjoint
intervals of consecutive odd primes. Every such pair has a unique
positive lag after ordering its starts, with two possible orders.
At each retained start there are at most $2j$ intersecting partners,
including itself, since all are in $[m-j,m+j)$. The cost $2j|S_j|$
is absorbed by applying the bound at $c/2$. The equivalence with
the trimmed criterion uses the same retained sets.
[Finite comparison](SeparatedCollision.lean#L13-L53) ·
[Dyadic equivalence and prime implication](SeparatedCollision.lean#L55-L87).

For a strict starting-prime cutoff $X$, choose $X=p_{N-1}+1$.
This selects the same starts and still requires $j-1$ further primes.
Equivalently, comparisons may be restricted to intervals ending below
$X$ by deleting the final $j-1=o(N)$ starts. Both identifications are
direct counting deductions. Matching residues compare *all* coordinates,
and impose no coprimality restriction on the lag. No estimate of the
required size for the separated count is established here.

A bound outside $o(N)$ exceptional **lags** alone can fail even for
balanced digits. Here is a mathematical counterexample. Put markers at
$p_1=0$ and $p_{i+1}=p_i+g_i$, where $g_i=1+\lfloor(\log_2 i)/8\rfloor$.
Flip the alternating stream at precisely the marked positions.
Since $g_i\to\infty$, the marker density is zero. The stream stays
balanced and equal adjacent bits have density zero, violating pair
uniformity. Moreover any length-$j$ interval contains $o(j)$ markers
uniformly in its position. For any fixed $B$, discard a finite initial
set after which gaps are at least $B$, leaving at most $1+j/B$ markers
in such an interval.

At $N=2^j$ an odd lag would require complementary marker patterns,
impossible for large $j$. An even lag preserves the marker pattern.
Every tested word then contains at least two markers, since indices
through the guard digits are at most $2^j+j+1$, with gaps at most
$1+(j+1)/8$ there. If the first markers in matching words have indices
$i<i'$, then $g_i=g_{i'}$. By monotonicity the lag $p_{i'}-p_i$
is a multiple of this common gap. When $i'<2^{j-\sqrt j}$ the lag is
at most $O(j2^{j-\sqrt j})=o(N)$. For larger $i'$ there are only
$O(\sqrt j)$ possible gaps, each of order $j$, hence at most
$O(N/\sqrt j)$ possible lags. Thus all but $o(N)$ lags have **zero**
matches. A useful bound must still control how many starts the
exceptional lags can affect.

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

For a hand check, the first 19 odd-prime bits are
`1011001101001101011`. At $j=4$ the 16 length-four starts contain
`0110` at positions 1, 5 and 11, counting from zero. This is the only
type above multiplicity two. Its three starts contribute nine ordered
pairs, leaving $32-9=23$ pairs after deletion.

The same census at $j=20$ gives the following exact counts. Each row
discards all starts of types with $C_w>T$.

| $T$ | Discarded types | Discarded starts | Retained ordered pairs |
|---:|---:|---:|---:|
| 2 | 110291 | 393876 | 981844 |
| 4 | 14717 | 80794 | 2026530 |
| 8 | 160 | 1497 | 2466415 |
| 16 | 0 | 0 | 2480496 |

```sh
python3 scripts/error_discrepancy.py --primes 1048576 --coarse-bits 20 --histogram 20 --json |
  python3 -c 'import json,sys
h=json.load(sys.stdin)["histogram"]
for t in (2,4,8,16):
    print(t,sum(x>t for x in h),sum(x for x in h if x>t),sum(x*x for x in h if x<=t))'
```

An independent count reproduced these rows. These fixed thresholds at
one sample size do not give the required limits for every positive rate.

### Ordered pairs and positive lags

```sh
python3 -I scripts/prime_word_pairs.py --cutoff 16290074 --length 20 --threshold 8 \
  --lag 1 --lag 19 --lag 20 --lag 21
python3 -I scripts/prime_word_pairs.py --primes 16 --length 4 --lag 4
python3 -B -m unittest discover -s tests -p test_prime_word_pairs.py -v
```

At cutoff 16290074 the last starting prime is 16290073. The 1047079
retained starts contribute 1047079 self-pairs, 66 intersecting ordered
pairs with unequal starts and 1419270 disjoint ordered pairs. These sum
to 2466415. For positive lags 1, 19, 20, 21 the one-direction counts
are 0, 2, 0, 5 respectively. At length four and 16 starts without
deletion the lag-four count is one. Deleting words occurring more than
twice removes that pair. An independent sieve reproduced the counts
and the CLI tests compare every lag on small samples with direct
enumeration using trial division.

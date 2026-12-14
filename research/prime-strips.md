# How many primes can a matching interval skip?

Authors: Eric Vergo, OpenAI Codex.

A proposed route to binary normality of ρ compares the modulo-four words
of consecutive odd primes in two short, separated intervals. The needed
estimate remains open. **Allowing a vanishing fraction of skipped primes
preserves the test. Allowing a positive fraction even on a subsequence
makes it fail for every binary stream.** The unrestricted union over
admissible prime offsets is already too large before any sieve is applied.

## The exact prime estimate

Write $p_0=3,p_1=5,\ldots$ for the odd primes. For each $j$ put
$N=2^j$ and $H=j^3$. All starting primes are below or equal to $p_{N-1}$.
Select a single family $S_j⊆[0,N)$ of indices with $|S_j|/N→1$ and
$p_{m+2j}≤p_m+H$ for every retained start $m$. Count **ordered**
pairs $m,n∈S_j$ satisfying
$$
 |p_m-p_n|>H,\qquad
 p_{m+i}≡p_{n+i}\pmod 4\quad (0≤i<j).
$$
The strict inequality separates the closed intervals of width $H$.
For every $c>0$ the desired upper bound is $Ne^{cj}$ eventually.
Only the starting primes obey the sample cutoff. The shortness check uses
$2j$ further primes, even though exact word matching uses just $j-1$.
The [statement](PrimeStripTargets.lean#L13-L50) and
[reduction](PrimeStripReduction.lean#L69-L86) give an equivalence with
the [trimmed dyadic estimate](word-collisions.md#what-deletion-allows).
Either estimate implies normality of ρ. Normality alone does not imply
the prescribed dyadic estimate for general streams, even after trimming.
[Counterexample for every preassigned scale](word-collisions.md#what-deletion-allows).

Two unconditional estimates justify the choice of intervals.

1. For $j≥2$ put $X=16Nj$. Then $p_{N+2j}≤X$. Indeed
   $\log X≤4j\log 2$ and Chebyshev's inequality
   $π(X)≥X\log 2/\log X$ gives at least $4N$ primes.
   Summing $p_{m+2j}-p_m$ over all starts telescopes to at most $2jX$.
   Consequently at most $32N/j$ starts fail shortness.
   [Guard bound and span count](PrimeStripHeight.lean#L13-L79).
2. At most $2H+1$ other or identical integer starts lie within distance
   $H$ of a given starting prime. Restoring these pairs costs at most
   $(2H+1)|S_j|$. Apply the separated bound with rate $c/2$ to absorb
   this loss. [Finite comparison](OrderedPairCounting.lean#L60-L83) ·
   [Limit argument](PrimeStripReduction.lean#L42-L67).

### What a sieve would have to count

Let $a=p_m$, $b=p_n$ and order the pair by $a<b$. For each strip choose
an increasing list of offsets $0=u_0<\cdots<u_{j-1}≤H$ and similarly $v$.
Require each selected position to be prime. Require every integer strictly
between the first and last selected primes, except the selected positions,
to be composite. Impose $a+u_i≡b+v_i\pmod4$ for each $i$. With the
retention and separation conditions above, each matching pair of starts
then contributes exactly one pair of offset lists. The target for the
sum over positive separations $b-a>H$ and both lists is $Ne^{cj}/2$.
This is a direct counting reformulation.

For a fixed separation and two fixed lists, ignoring intervening integers
produces a prime tuple with shifts $\{u_i\}∪\{b-a+v_i\}$. The project's
[fixed tuple estimate](PrimeTupleUpperBound.lean#L129-L139) bounds each
fixed nonempty pattern $T$ by $O_T(X/(\log X)^{|T|})$. The constant
and the onset of the estimate can depend on $T$. Here $|T|=2j$ grows,
and the separation and lists also vary. The [finite bound](PrimeTupleUpperBound.lean#L49-L58)
takes $M=B!$ with $B$ covering every offset and $2|T|^2$.
Its [first term](PrimeTupleSieveAsymptotic.lean#L14-L20) is already at
least $M^{|T|}$, exceeding $X$ eventually at these parameters.
Uniformity alone would still leave the following obstruction.

## The sharp deletion threshold

For any binary stream and any finite set $S$ of starts let $P_0$ be
the number of ordered matches of length $j$, including self-pairs.
For $P_s$ keep the initial digit on each side and independently choose
$j-1$ further positions in increasing order among the next $j-1+s$.
A pair counts once if the two selected strings agree. Thus $s$ is the
budget **per side**, and unused positions can lie at the end.
For $j≥1$, $0≤t≤s$ and $2t+1≤j$,
$$
 \frac{|S|^2}{2^{j-t}} ≤ P_s ≤
 \binom{j-1+s}{s}^{\!2}2^s P_0.
$$
[Definitions and bounds](SkipPairTargets.lean#L18-L32) ·
[Lower proof](SkipPairLower.lean#L12-L91) ·
[Upper proof](SkipPairUpper.lean#L12-L146).

For the lower bound take $t$ successive triples just after the initial
digit. Within each triple retain two equal bits, then read the remaining
suffix unchanged through offset $j+t-1$. Each of the $t$ doubled output
pairs uses one free bit, so at most $2^{j-t}$ words result. Cauchy–Schwarz
on their counts proves the claim. For the upper bound use the graph of
length-$(j+s)$ inputs joined when they have a common allowed output.
Choose both retained index sets and then the missing $s$ bits of the
second input. This bounds the number of neighbors by the stated factor.
For input counts $A,B$ use $2AB≤A^2+B^2$ and symmetry. Collisions of
full inputs are at most collisions of their length-$j$ prefixes.

The [asymptotic theorem](SkipThreshold.lean#L109-L127) applies to
arbitrary nonmonotone budgets $s(j)$. One dense family $S_j$ with
$P_{s(j)}≤Ne^{cj}$ eventually for every $c>0$ exists **if and only if**
the trimmed exact criterion holds and $s(j)/j→0$. For necessity use
$t=\min(s,\lfloor(j-1)/2\rfloor)$ and $|S_j|≥N/2$ eventually.
For sufficiency the extra factor is $e^{o(j)}$, since for fixed $x>0$
$$
 \binom{j-1+s}{s}x^s ≤ (1+x)^{j-1+s} ≤ e^{(j-1+s)x}.
$$
Take $x$ arbitrarily small. On the prime strips the same threshold
applies after removing nearby pairs, by the polynomial loss above.
For larger budgets one may cap at $j$ for the lower bound, ensuring
every selected prime remains in the short strip.

### Why all offsets fail

Every per-side budget of $j$ in a short strip gives valid increasing
prime lists within height $H$. Thus even counting only the **existence**
of lists giving a match, while dropping the compositeness requirements,
violates the proposed estimate. [Prime-list bridge and obstruction](PrimeStripObstruction.lean#L42-L69).

In fact this unrestricted version has at least $(1/4-o(1))N^2$
ordered matches on any dense family of short starts. Among the next
$2j-1$ odd primes, choose $j-1$ with residue one if possible and
otherwise $j-1$ with residue three. Keeping the initial residue
and $j-1$ copies of the chosen residue yields one of four possible words.
Cauchy–Schwarz gives at least $|S_j|^2/4$ matches before removing nearby
pairs. The [finite inequality](FreeOffset.lean#L30-L48)
subtracts at most $(2j^3+1)|S_j|$. Dividing by $N^2$ gives the
asymptotic claim directly.

## A small check

At $j=5$ take starts 1 and 31. The first six primes at each are
$5,7,11,13,17,19$ and $137,139,149,151,157,163$. The separation is
$132>125$. The consecutive length-five words disagree. Skip 13 and
149 respectively to obtain residues $1,3,3,1,3$ from each. These are
the only two orientations of the majority-code match for $t=1$.

```sh
python3 -I scripts/prime_word_pairs.py --primes 32 --length 5 --strips --majority 1 --majority 2
python3 -I scripts/prime_word_pairs.py --primes 256 --length 8 --strips --majority 1 --majority 3
python3 -B -m unittest discover -s tests -p test_prime_word_pairs.py -v
bash research/check-word-collision.sh
```

| $j$ | Short starts | Separated ordered pairs | Exact matches | Majority $t=1$ | Majority $t=\lfloor(j-1)/2\rfloor$ |
|---:|---:|---:|---:|---:|---:|
| 5 | 32 | 12 | 0 | 2 | 2 |
| 8 | 256 | 31722 | 198 | 354 | 1330 |

Use the JSON `strips` object for these counts. The majority columns
test the deterministic construction only. They give lower bounds on
all matches with the same skip budget. An independent trial-division
census reproduced both rows. These finite counts establish no bound
on the asymptotic exact prime statistic.

## Substitutions and insertions

Fix any integer budgets $0≤t(j)<j$ for $j>0$. Both inputs now have
length $j$. Keep their first digit, which must agree. On the two
suffixes consider any of the following tests.

1. At most $t(j)$ coordinates disagree.
2. A single alignment spends at most $t(j)$ operations in total.
   Each substitution, deletion or insertion costs one, each copy zero.
3. Insert up to $t(j)$ arbitrary digits **per side** so both suffixes
   become the same word. Each original digit must survive.

For each comparison the dyadic estimate on a dense retained family
holds exactly when the trimmed exact estimate holds and $t(j)/j→0$.
The [comparison principle](EditPairThreshold.lean#L113-L140)
requires that a common prefix of length $j-t$ implies acceptance and
that every accepted pair has a common subsequence of length $j-t$
containing the first digit on both sides. Both requirements are
[verified for the three tests](WordEdit.lean#L179-L180).
The lower bound follows by grouping prefixes into $2^{j-t}$ bins.
For the upper bound the factor relative to exact matches is at most
$(\binom{j-1}{t}2^t)^2$, by comparing the retained subsequences and
bounding the gain from dropping the final $t$ digits.

For example, `0011` and `0110` have suffixes `011` and `110`.
They disagree twice and have minimum alignment cost two. Both fit
into `0110` by one insertion each. So only the insertion test accepts
at budget one. The pair `0011`, `1011` always fails because the initial
bits differ.

If extra candidate positions have prescribed arithmetic locations or
residues, the common-subsequence bound still applies when they obey the
same length and insertion budgets. The converse obstruction needs
prefix inclusion, which such restrictions can break. Many matches in
the relaxed comparison do not imply many exact matches.

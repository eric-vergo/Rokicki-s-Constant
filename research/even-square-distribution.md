# The limiting distribution as even exponents vary

Authors: Eric Vergo, OpenAI Codex.

The [distribution theorem](external/EvenSquareDistribution.lean) gives
an atomless limiting law with full interval support and a measurable
carrier of Hausdorff dimension zero. The [dyadic cell laws](even-square-frequency.md)
also give explicit finite bounds.
Write $p_i$ for the odd primes starting at three and $d_i$ for their
class-three indicators. The parameter $m$ runs through the positive
integers and each $M_{2m}$ is already a prime limit.

## A random subsequence

Use an independent fair parity and independent events $B_i$ of
probabilities $1/p_i$. Delete digit $i$ when $B_i$ occurs, except
that for odd parity we spare the first such digit with $d_i=1$.
The Chinese remainder theorem gives exactly this law on every
finite set of tests for uniform residues of $m$ modulo twice the
product of the tested odd primes. To apply the exception rule,
take an initial segment of tests.

For each fixed $k$, failure to retain $k$ digits through $N+k$ tests
has probability at most $k/p_N$, by the union bound on the last $k$
tests at indices $N$ through $N+k-1$. The same bound holds for the empirical proportion through
every $X$, by counting multiples. Thus infinitely many digits survive
almost surely. Let $Y$ be the binary number written by these digits.

For any continuous $f$ on $[0,1]$, approximate both $f(Y)$ and
$f(M_{2m})$ by $f$ at the value of the first $k$ retained digits,
using $f(0)$ if the finite cutoff leaves them undecided. The error
in each average is at most the modulus of continuity at $2^{-k}$
plus $2\|f\|_\infty k/p_N$. For fixed $k,N$ the finite average
converges by periodicity. Let $N$ tend to infinity and then let $k$
tend to infinity. This proves weak convergence of the empirical
measures to the law of $Y$. Every open subinterval has positive
mass because an entire closed dyadic subinterval can be put inside
it, and the corresponding retained word has positive probability.
Indeed fix even parity, choose a subsequence of primes with the required
classes, and prescribe deletions of exactly the unchosen primes through
its last member. Each of those finitely many requirements has positive
probability and they are independent.

## The Lean construction

The [product measure](external/EvenSquareProduct.lean) samples independent
uniform residues at all primes, including the parity coordinate at two.
[Finite equidistribution](external/EvenSquareCRT.lean) and the
[stream identity](external/EvenSquareStream.lean) identify the empirical
samples. The [weak convergence proof](external/EvenSquareWeak.lean) uses
upper envelopes on finite cylinders for both $f$ and $-f$. These converge
almost surely by continuity at any stream retaining infinitely many digits.
Dominated convergence and the finite residue averages then give the desired
limit. The [support proof](external/EvenSquareSupport.lean) places a whole
cylinder around a suitable actual finite-exponent value in each open interval.

The [weighted sum](external/EvenSquareWeights.lean) of
$1/\sqrt{i+1}$ over indices where $B_i$ occurs has finite expectation,
bounded by $\sum_{i\ge0}(i+1)^{-3/2}$. When this sum is bounded by an
integer $K$, at most $K\sqrt n$ of the first $n$ digits are deleted.
The [carrier](external/EvenSquareCarrier.lean) is the countable union of
the compact images of these closed bounded sets. For $m\ge K$, each
[pattern](external/EvenSquareCover.lean) of at most $2Km$ deletions among
the first $4m^2$ positions fixes at least $m^2$ digits. Padding the list
of deletions gives at most $(4m^2+1)^{2Km}$ sets of diameter at most
$2^{-m^2}$. For every positive dimension parameter the sum of these
diameters raised to that power tends to zero. This proves
[dimension zero](external/EvenSquareDimension.lean) on each piece and
their union.

### Why no single value carries mass

Fix $x$ and $K$. Let $A$ be the streams of weight at most $K$ reading
$x$, and $E_n$ the [excess](external/EvenSquareEnvelope.lean) of streams
agreeing with some representation of $x$ on the initial coordinates
through $n$ but reading a different value. Almost sure continuity
gives $\Pr(E_n)\to0$. For each $i\ge n$, let $A_i$ consist of streams
in $A$ deleting digit $i$. Changing that zero residue to any nonzero
value [restores just that digit](external/EvenSquareInsertion.lean).
The tail $y$ at the insertion point lies strictly between zero and one,
so $(d_i+y)/2\ne y$. The $p_i-1$ [disjoint translates](external/EvenSquareTranslation.lean)
of $A_i$ therefore lie in $E_n$, giving $\Pr(A_i)\le 2\Pr(E_n)/p_i$.

For a finite set of indices beyond the cutoff let $u$ be the sum of
their reciprocal primes. The number of zero residues has mean $u$ and
[variance at most $u$](external/EvenSquareVariance.lean). At most one
hit is spared. The resulting [second-moment bound](external/EvenSquareConcentration.lean)
gives $u\Pr(A)\le 3+2\sum_i\Pr(A_i)\le3+4u\Pr(E_n)$.
The divergent prime reciprocal sum lets $u$ grow arbitrarily large
for each $n$. Thus $\Pr(A)=0$. Taking the countable union over $K$
[excludes atoms](external/EvenSquareNoAtoms.lean).

### Digits and arithmetic

For any strictly increasing retained index sequence $s$, deleting digits
changes the number of occurrences of a fixed length-$L$ word among the
first $n$ starts by at most $(L+1)(s(n+L)-n-L)$.
The [deterministic transfer](SparseDeletion.lean) therefore preserves all
fixed-word frequency limits along every subsequence of cutoffs when
$s(n)-n=o(n)$. This holds for every sparse sample on the same event.
The single-digit mean is one half, so no tail can be constant. Hence
[for almost every sample](external/EvenSquareSample.lean), binary normality
is equivalent to binary normality of Rokicki's constant. This transfer
uses no atomlessness hypothesis and does not settle normality.

By contrast, atomlessness excludes every prescribed countable set.
[Almost every sample](external/EvenSquareNoAtoms.lean) is transcendental
and differs from every $M_{2m}$ simultaneously. This is a statement
about the limiting probability measure. The empirical samples themselves
always belong to the countable set of finite-exponent values.

### Frequency of exact arithmetic relations

The [null-boundary law](external/EvenSquareBoundary.lean) applies to
every set with boundary of measure zero. In particular every fixed finite
set occurs with limiting frequency zero. For each fixed finite family of
nonzero polynomials over a real subfield, the union of their real root
sets is finite. This covers bounded-degree, bounded-height integer
polynomial relations between $M_{2m}$ and $ρ$ **after** discarding
polynomials that become identically zero upon substituting $ρ$.

The [field separation law](external/EvenSquareSeparation.lean) uses
$K=ℚ(ρ)$. It is countable, being the set of ratios of rational
polynomials evaluated at $ρ$ with nonzero denominator. The affine
formula puts every $M_{2m}$ in $K$. Almost every draw from the limiting
law is transcendental over $K$. This alone does not prove algebraic
independence of the pair since transcendence of $ρ$ is open.
One cannot exchange the countable union and the empirical limit.
The tests $X-M_{2j}$, for all positive $j$, collectively vanish at
every empirical value. Their combined root set has probability zero
under the limiting law. Its closure is the full interval.

### Reproduction

Use the [prepared dependency pins](even-square-laws.md#reproduction-and-scope).
The offline launcher includes the additional theorem checks.

```sh
python3 -I -B research/external/check-quartic.py --even-squares
python3 -I -B research/check-even-frequency.py
```

Verification used direct CLI builds and stock kernel replay on prepared
dependencies. The combined launcher was inspected separately. The finite
check covers every parity and divisor pattern through 11 against the
2310 residue classes. It verifies the second moment and all 50 cases
where restoring an omitted prime must leave all other decisions fixed.

## What if the input is algebraic?

**Test of the proposed inference.** Suppose $ρ$ were algebraic. Every
finite-exponent value would then be algebraic by its affine formula.
The [checked separation law](external/EvenSquareSeparation.lean) still
puts almost every limiting sample outside the algebraic closure of
$ℚ(ρ)$. Weak convergence permits this. The following arguments on paper
test whether the other properties of the law rule it out.

### A counterexample to rigidity from the distribution alone

Replace only the input digits by those of any irrational $α∈(0,1)$,
for instance $\sqrt2-1$. Keep the prime-indexed deletion rule, including
its parity exception at the first hit on a prime congruent to three
modulo four, unchanged. The finite values now model deleting
digits of $α$. Only the original input has the established interpretation
as least-nonsquare probabilities. Each finite deletion gives $2^kα+r$
with $r$ dyadic rational. Nevertheless the model has the same conclusions
of weak convergence, full support, zero-dimensional concentration,
atomlessness, almost sure transcendence over $ℚ(α)$ and equivalence
of binary normality to that of its input.

Here are the hypotheses used in this comparison.

* The residue averages, almost sure continuity and cover count use only
  the deletion process and the binary tail bound. Even parity allows any
  finite deletion pattern. Infinitely many occurrences of each symbol in
  the input therefore realize every prescribed finite output word.
* For either symbol, the event that no copy survives after a fixed index
  has probability at most $1/p_i$ for every later occurrence $i$. Hence
  both digits survive infinitely often almost surely. Restrict the fiber
  argument to this full-measure measurable event, so all tails are
  interior. The translation and second-moment estimates are unchanged.
  The deterministic frequency transfer then gives normality equivalence.
  No digit-frequency conjecture about $\sqrt2-1$ is required.

### A deterministic test using the gaps between deletions

Number positions starting at one. Delete infinitely many digits at
$n_1<n_2<\cdots$, leaving infinitely many, and call the output $β$.
After just $k$ deletions the value is
$C_k=2^kα+m_k/2^{n_k-k}$ with $m_k$ integral. It agrees with the output
for at least $n_{k+1}-1-k$ digits, so
$|β-C_k|≤2^{1+k-n_{k+1}}$. At most one $C_k$ can equal $β$, since
distinct slopes and rational intercepts would force $α$ rational.

If both numbers are algebraic, let $d=[ℚ(α,β):ℚ]$ and choose a fixed
positive integer $b$ clearing their algebraic denominators. Then
$b2^{n_k-k}(β-C_k)$ is an algebraic integer. Each other conjugate has
size $O(2^{n_k})$, since $|m_k|≤2^{n_k}+2^{n_k-k}$. For all but at most
one $k$, the absolute norm is at least one. Thus
$n_{k+1}≤d n_k+O(1)$. **Unbounded successive ratios force transcendence
of the output for an algebraic irrational input.** No density assumption
is needed for this implication.

In the residue model the ratios are unbounded almost surely. The sum
of reciprocal odd primes diverges, so independence gives infinitely
many hits, with at most one spared. The prime number theorem gives
$p_i\gg(i+1)\log(i+2)$. Hence the expected sum over hits of
$1/\log(i+2)$ is finite. Splitting this almost surely convergent sum
at a fixed cutoff and then letting that cutoff grow shows the number
of deletions through position $N$ is $o(\log N)$. Bounded successive
ratios would require at least a constant times $\log N$ deletions.
This gives a second reason why typical transcendence is consistent
with an algebraic input.

### What could distinguish the prime input?

[Bailey, Borwein, Crandall and Pomerance](https://math.dartmouth.edu/~carlp/PDF/algebraic13.pdf#page=1)
give a lower bound of order $N^{1/d}$ for the number of ones through
position $N$ of an algebraic irrational of degree $d$. The prime word
already has about $N/2$ ones. Two separate sufficient targets are open.

1. Construct an irrational number algebraic over $ℚ(ρ)$ whose ones
   count falls below every such bound along suitable cutoffs. This
   digit-count test does not require a deletion representation.
2. Construct $β$ by deleting infinitely many digits of $ρ$ at positions
   $n_1<n_2<\cdots$ with unbounded $n_{k+1}/n_k$, retaining infinitely
   many digits, and prove that **this output** is algebraic over $ℚ(ρ)$.
   If $ρ$ were algebraic, $β$ would then be algebraic over $ℚ$, contradicting
   the norm bound. Zero deletion density alone does not give the required
   ratios, as deletion at the squares illustrates.

The
[local prime race](prime-race-lower-bound.md) supplies information on
the actual digit order, but an obstruction to short repeated periods
does not supply the exceptional approximations or repeated prefixes
needed by the [transcendence criteria](transcendence.md).

## Alternative mathematical argument for no atoms

Partition the prime **indices** into blocks $[L,2L)$ for $L=2^j$.
By the [mean of the actual digits](../RokickiConstantPNT/DigitDensity.lean),
the first half $[L,3L/2)$ contains at least $L/8$ zeros and the
second half contains a one for all sufficiently large $j$. Indeed
each such count is $L/4+o(L)$ by subtracting initial counts.

Fix any target binary word of infinite length. Condition on parity
and the entire history before the block. Consider two events.

1. No $B_i$ occurs in the block. Its probability $a$ exceeds $1/2$,
   since $p_i≥2i+3$ and the sum of the probabilities is at most
   $L/(2L+3)$.
2. Exactly one $B_i$ occurs, at a zero in the first half. Its
   probability is $a\sum_i 1/(p_i-1)$ over these candidate indices,
   at least $L/(16p_{2L})$.

Each candidate zero is always deleted on the second event. The spare
digit rule cannot change this, and every other digit in the block
survives. For each candidate, the two output strings disagree at
the position immediately before the next one in the unshortened block.
This position exists because a later one occurs inside the block.
There the unshortened output has zero and the shortened output has
one. Both positions are measured after the same previously retained
prefix. Thus if event 1 remains compatible with the target, every
outcome of event 2 is incompatible. Otherwise all of event 1 fails.
For every earlier history the conditional probability of still matching
is at most $1-L/(16p_{2L})$.

The sum of these losses diverges. In fact the sum of $1/p_i$ on the
next block $[2L,4L)$ is at most $2L/p_{2L}$, and the reciprocal sum
over odd primes diverges by the [prime reciprocal theorem](../RokickiConstant/Chi4.lean).
Multiplying the conditional bounds shows that the largest probability
of any retained word of length $2L$ tends to zero. Matching such a
word implies matching every emitted digit from the first $2L$ tests.
Each real has at most two binary expansions, so the law has no atoms.
Consequently the empirical frequencies converge for **every** interval,
regardless of its endpoint convention.

## Alternative cover of dimension zero

Among the first $2n$ tests the expected number of $B_i$ is at most
$\sum_{i<2n}1/(i+1)≤1+\log(2n)$. Markov's inequality bounds the
probability of more than $\lfloor\sqrt n\rfloor$ such events by
$(1+\log(2n))/\sqrt n$. On $n=2^j$ these bounds are summable.
By the first Borel–Cantelli lemma, almost surely all sufficiently
large such $n$ have at most $\lfloor\sqrt n\rfloor$ deletions.

For these outcomes the first $n$ retained digits are specified by
a subset of at most $\lfloor\sqrt n\rfloor$ deleted indices among
the first $2n$. There are at most
$(1+\lfloor\sqrt n\rfloor)(2n)^{\lfloor\sqrt n\rfloor}=\exp(o(n))$
such choices. Cover the resulting real numbers by the corresponding
closed intervals of length $2^{-n}$. For every $s>0$ the sum of the
$s$th powers of their lengths tends to zero. For each fixed starting
index the intersection of all subsequent covers therefore has
Hausdorff dimension zero. Their countable union still has dimension
zero and has probability one.

Together these arguments give a singular continuous law with full
support. The full-measure set has Hausdorff dimension zero. The
topological support is the entire interval and has dimension one.

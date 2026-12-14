# The limiting distribution as even exponents vary

Authors: Eric Vergo, OpenAI Codex.

This is an independently reviewed mathematical argument. The
[formal dyadic cell laws](even-square-frequency.md) are separate.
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

## No atoms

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

## A full-measure set of Hausdorff dimension zero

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

# Choosing a deletion schedule to avoid every polynomial

Authors: Eric Vergo, OpenAI Codex.

This is a mathematical argument awaiting audit. It concerns a new schedule
chosen using the input. Keep it separate from the [fixed first-pair rule](deletion-family.md).

## Effective construction

Take any computable binary word with irrational reading $α$. Both bits
occur infinitely often, so arbitrarily late adjacent 10 pairs can be found
by search. There is a computable sequence of such pairs and a computable
rule using finite prefixes of paths $x:\mathbb N→\mathbb N$ to select one
digit per pair. The resulting readings, **including the common baseline**,
are algebraically independent over $\mathbb Q(α)$. Every other digit is
kept. Pair slots in the output obey the same lower growth bound as in
the fixed construction. For the prime word this gives an explicit method
of constructing a family from $ρ$ without deciding its transcendence.

Work in coordinates $B,L_1,\ldots,L_r$, with $B$ the baseline retaining
zeros and $L_i$ the difference of path $i$ from it. Integer polynomials
$P(A,T,Z_1,\ldots,Z_r)$ suffice after clearing denominators of coefficients.
Enumerate all such polynomials together with ordered lists of distinct
length-$n$ prefixes of natural number sequences, for all $r,n$, including
$r=0$. For each requirement, run rational interval arithmetic on the
coefficients after $A=α$. Enqueue the requirement once one coefficient
is certified nonzero. Dovetail these tests fairly, so all nonzero
specializations are eventually handled. There are infinitely many
certifiable requirements. No test for equality to zero is used.

Assume a finite schedule already fixed. Approximate all readings by
deleting only at its chosen pairs. A path's past choices are constant
on each sufficiently long prefix cylinder (all paths with that prefix).
When handling a requirement, intersect each of its cylinders with the
finite partition determined by the past choices. There are only finitely
many resulting nonempty pieces because past decisions used finitely
many tests for membership in specified prefix cylinders. Emptiness is
decidable by comparing prefixes, using that a finite list of strict
subcylinders cannot exhaust a cylinder over an infinite alphabet. Treat
the finitely many resulting ordered tuples of pieces in succession.
Every added switch tests membership in one of these pieces, so it never
splits the partition further during this requirement.

For one tuple let $d$ bound the total degree of $P$ in the reading
coordinates. Reserve one new pair for each piece of the tuple. Its switch
retains one exactly there. For each such pair, find $d+1$ possible output
positions $m$ giving a 10 at source index $m+k$, where $k$ is the number
of earlier pairs. Choose the ranges successively, respecting all growth
and protection bounds even after the largest possible earlier position.
The source shift depends only on $k$. Thus the positions can be chosen
independently, adding $d+1$ distinct increments $2^{-m-1}$ to each
difference. A nonzero coefficient of $P(α,T,Z)$ as a polynomial in $T$
cannot vanish on the entire product of these grids by repeated univariate
interpolation.

Finally reserve a pair where every path keeps zero. This changes no
difference. Its $d+1$ possible positions give distinct new baseline
approximants. Indeed deleting a one at position $m$ subtracts
$(1-t)2^{-m-1}$, where $t$ is the tail after that one and $0≤t<1/2$
since the next digit is zero and the input is irrational. These intervals
are disjoint for different $m$. Hence at least one choice makes the
specialized polynomial nonzero. Find one by running interval tests on
all finitely many choices in parallel. The approximants are computable
by literal finite deletion.

After each tuple use the strict inequality to fix a lower bound on the
next pair position
so all future extensions preserve it. If that position is at least $M$,
the baseline and each difference change by at most $2^{-M}$, so interval
arithmetic finds a sufficient bound. Preserve these bounds for all later
steps. Distinct paths separate at a common finite length, hence every
would-be relation is eventually excluded. Adding the baseline back to
each difference is an invertible linear change of variables. A computable
path gives a computable reading, and arbitrary paths use their prefixes
as input to the same rule.

## Limits of the argument

This construction works even for a computable algebraic irrational such
as $\sqrt2-1$. The independence produced here therefore cannot by itself
exclude algebraicity of $ρ$. The independent family is engineered by
choosing positions and switch tests during the search. It gives no
answer about dependence for the fixed schedule. Both constructions have
zero-density deletions and preserve all fixed-word frequency limit points.

## An effective subfamily with the original pair slots

One can also **keep** the fixed baseline $B$, the slots and the entire
[original prefix rule](DeletionPathTargets.lean). Here the conclusion
concerns the selected path readings alone. There is a computable binary
tree of paths $x:\mathbb N→\mathbb N$ on which the $Y_x$ are algebraically
independent over $\mathbb Q(B,ρ)$. The same holds for the $L_x$ separately,
since translation by $B$ is invertible over that field. Including both
families together would give linear relations. Including $B$ as another
independent element over this field is impossible.

For comparison, even without a construction the full family of independent
differences over $\mathbb Q$ loses at most two coordinates on adjoining
$B$ and $ρ$ to the base field. For each new scalar, if it is transcendental
over the current family, keep the family. Otherwise, if it is transcendental
over the current base, take a minimal finite subset over which it becomes
algebraic and exchange one element of that subset for the scalar.
If it is algebraic over the current base there is nothing to exchange.
This argument does not compute any surviving coordinate.

For the effective version start with a single root. At each stage split
each current leaf into two children with distinct new entries. Process
requirements on **addresses in this binary tree**, independent of the
entries assigned to the addresses. A requirement specifies distinct nodes
at one binary level and a polynomial in as many $L$ variables, with
coefficients in $\mathbb Z[B,ρ]$. Clear denominators to cover the entire
field. Enumerate every such formal requirement. At stage $s$ advance the
first $s$ coefficient tests to precision tending to zero, using the computable
numbers $B,ρ$. Process every certified requirement whose address level
exists and which has not already been handled. There are finitely many
at a stage. A requirement with any nonzero coefficient is eventually
processed, even though its original nodes may by then have many descendants.

For one requirement, treat all tuples of current leaves extending its
specified nodes, in succession. Maintain a common prefix length for all
leaves, extending them by one entry when handling a tuple. A prefix of
length $n$ fixes the finitely many summands for lengths $0,\ldots,n$ in
$L$. Changing entry $n$ leaves those summands intact and adds exactly
one summand for length $n+1$. Different choices of the entry give distinct
new codes, hence distinct increments. The concrete [list encoding](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/List.lean)
uses zero for the empty list and one plus the natural pairing of the head
and tail codes otherwise. The finite-function encoding uses a list of indexed
entries. Pairing dominates each input, so a sufficiently large new entry
forces its label and **every future descendant label** above any prescribed
threshold. The same bound applies when splitting binary nodes. Alternatively,
impose the threshold on every new entry at every later stage.

For degree bound $d$, use $d+1$ admissible choices per participating leaf.
Choose one combination giving a nonzero polynomial value on these extended
partial sums. Product-grid interpolation guarantees existence, and
dovetailed interval evaluation finds it. Extend the nonparticipating
leaves arbitrarily subject to existing bounds. After **each tuple** require
all later entries large enough that every remaining tail is too small to
destroy the strict inequality. For labels $k≥K$ the sum of all possible
remaining weights is at most $2^{-m_K}≤2^{-K}$, so this is an effective
test. Splitting resumes after the stage. Every infinite binary branch
defines a path, computably relative to its bits. A finite tuple of distinct
branches separates at some finite level and thus satisfies every applicable
requirement.

Since the fixed baseline is irrational by [polynomial exclusion](external/DeletionLinear.lean),
it cannot belong to the rational function field over $\mathbb Q$ generated
by these selected $L_x$. Indeed $B Q(L)=P(L)$ with $Q(L)≠0$ would give
a nonzero polynomial relation over $\mathbb Q(B,ρ)$ by irrationality.
The proof gives no such exclusion for the unrestricted family.

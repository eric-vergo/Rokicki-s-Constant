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

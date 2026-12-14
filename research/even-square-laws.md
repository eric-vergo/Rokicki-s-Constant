# Least nonsquares on every even-power population

Authors: Eric Vergo, OpenAI Codex.

Fix an even integer $b≥2$. Count primes $P$ in increasing order subject to
$P≡1\pmod b$ and $x^b=2$ having a solution modulo $P$. All probabilities
below are relative natural densities in this population. Each radix has
its own population. Even at $b=2$ the congruence excludes $P=2$.

## Which tests survive

Two is a square. For any odd prime $q$ dividing $b$, reciprocity gives

$$
q\text{ is a square modulo } P
\quad\Longleftrightarrow\quad
q≡1\pmod4\text{ or }P≡1\pmod4.
$$

Thus divisors in class one are squares and divisors in class three all
have the sign of $-1$. That sign is positive if $4\mid b$ and fair otherwise.
For any $n$ distinct odd primes outside $b$, the signs are independent
and fair, jointly with the sign of $-1$ when free. Every allowed assignment
including the sign of $-1$ has mass $2^{-n}$ if $4\mid b$ and $2^{-n-1}$
otherwise. At a tested prime $P=q$, zero counts as a square. For any fixed
finite group of tests these coincidences cannot affect a density.
[Statements](external/EvenSquareTargets.lean) ·
[Joint theorem](external/EvenSquareSigns.lean).

Start with the odd primes in order. Delete all divisors of $b$, except
that when $4\nmid b$ keep the **least** prime divisor congruent to three
modulo four if one exists. Write $s_0,s_1,\ldots$ for the retained primes.
The genuine least positive nonsquare $\ell(P)$ belongs to this list at
every eligible $P$. Its distribution and class-three probability are

$$
\Pr(\ell(P)=s_i)=2^{-i-1},\qquad
M_b=\Pr(\ell(P)≡3\pmod4)=
\sum_{i≥0}[s_i≡3\pmod4]2^{-i-1}.
$$

The geometric tail after $N$ tests has mass $2^{-N}$.
[Support](external/EvenSquareFresh.lean) ·
[Rank and class densities](external/EvenSquareRanks.lean) ·
[Complete result including radix two](external/EvenSquareLeast.lean).

## Why adjoining a root of two adds no other constraints

The [auxiliary primes](external/EvenSquareWitness.lean) separate a new
square test from all previous ones by the Chinese remainder theorem,
Dirichlet's theorem and reciprocity. They only need two to be a square.
To separate $-1$ first when $4\nmid b$, take $p≡1\pmod b$ and $p≡7\pmod8$.

Write $b=2n$ and $x^b=2$. A Frobenius automorphism fixing $x^n$ and
the roots of unity of order dividing $b$ sends $x$ to $vx$ with $v^n=1$.
Some odd power of that automorphism agrees on $x$ with an element of
the commutator subgroup, which fixes roots of unity and rational square
roots. For odd $n$ take the $n$th power. For even $n$, some commutator
subgroup element moves $x^{n/2}$, since a fourth root of two cannot lie
in an abelian Galois extension of the rationals. Its multiplier $w$ has
order dividing $n$ but not $n/2$, so $k=n/\operatorname{ord}(w)$ is odd
and $v^k$ is a power of $w$. This argument also covers $8\mid b$.

An odd power still flips the new square root. The two actions agree on
the old field, so the new square root cannot belong to it. Each new test
therefore doubles the degree. Complete splitting transfers these degree
ratios to densities, with any finite exceptional primes removed only at the
counting stage. Inclusion and exclusion gives all assignments.
[Rotation](external/EvenSquareRotation.lean) ·
[Frobenius](external/EvenSquareFrobenius.lean) ·
[Field separation](external/EvenSquareKernel.lean) ·
[Degree step](external/EvenSquarePolynomial.lean) ·
[Density transfer](external/EvenSquareDensity.lean).

## Direction, equality and range

Each $M_b$ is irrational. Its first digit gives the direction of the bias.
Unless $12\mid b$, the first retained prime is three and $M_b>1/2$.
For $12\mid b$, take the least odd prime outside $b$. Class one gives
$M_b<1/2$ and class three gives $M_b>1/2$.
[Bias and irrationality](external/EvenSquareBias.lean) ·
[Direction criterion](external/EvenSquareLeast.lean).

If $d_b$ primes were deleted, the original digits of $\rho$ and the
retained digits agree after shifting by $d_b$, beyond the final deletion.
For $N$ retained digits covering all deletions, let $A$ and $B$ be the
integers written by those digits and the original $N+d_b$ digits respectively.
Then

$$M_b=2^{d_b}\rho+C_b,\qquad C_b=(A-B)/2^N.$$

Lean takes $N=b$, which always suffices. Irrationality forces equal
deletion counts for equal masses. With equal counts it suffices to compare
the first $\max(b,c)$ digits of the retained sequences. For example, 28 and
44 delete 7 and 11 respectively, consecutive ones. Both give $2\rho-3/4$.
The masses at 12 and 20 are $2\rho-1$ and $2\rho-1/2$ respectively.
[Equality criterion](external/EvenSquareCollisions.lean).

For $2244=4·3·11·17$, the original digits through 19 are 1011001.
The retained primes 5, 7, 13, 19 give 0101. Thus
$M_{2244}=8\rho+(5-89)/16=8\rho-21/4$ and
$5/16<M_{2244}<6/16$. Irrationality excludes either endpoint.

Every finite binary word occurs. Choose increasing primes of class
three for ones and class one for zeros. Multiply four by the product
of all unchosen odd primes preceding the last chosen prime. This deletes
exactly the unwanted intervening tests. Approximating the midpoint of any
open subinterval of $[0,1]$ this way proves density even with $4\mid b$.
[Prescription and density](external/EvenSquareRange.lean).

For rational $a,c_b$ and any finite set of even radices,

$$a+\sum_b c_b M_b=0\quad\Longleftrightarrow\quad
\sum_b c_b 2^{d_b}=0\quad\text{and}\quad a+\sum_b c_b C_b=0.$$

The masses themselves span the two-dimensional rational space generated
by $1,\rho$. Indeed $M_2=\rho$ and any mass below one half has nonzero
correction. [Targets](external/EvenSquareRelationTargets.lean) ·
[Proofs](external/EvenSquareRelations.lean).

## Reproduction and scope

Run `python3 -I -B research/check-even-squares.py`. The census takes
$P<10^6$ for even radices 2 through 100 and 128, 168, 192, 210, 256.
Below 5,000 it also compares direct powers and direct sets of squares.
The observed class-three counts include 631 of 1,580 at 12, 70 of 80
at 60 and 9 of 34 at 84. The printed bounds instead use the first 24
retained digits and exact rational arithmetic. Separate checks construct
all 64 six-bit prefixes and the affine examples above.

The offline entry point on the prepared Lean 4.33 checkout is
`python3 -I -B research/external/check-quartic.py --even-squares`.
It uses upstream `8822f7ddef30fadbd92e1c6ab4ed897af356af5e` and
AINTLIB `1c1c74664e40071c2c2165bc55ca2616a67ccd6b`.

The distribution of $M_b$ as even $b$ varies is a separate question,
with the prime limit taken first. Mixed higher-power failure laws and
absolute densities of the eligible populations require further arguments.

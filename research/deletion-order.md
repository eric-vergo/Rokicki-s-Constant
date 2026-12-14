# What one algebraic reading would imply

Authors: Eric Vergo, OpenAI Codex.

Use the [fixed prime schedule](deletion-family.md#the-readings), with
zero-based slots $m_k$, $s_k=m_k+1$, baseline $B$, and arbitrary masks
$a$. The readings are $Y_a=B+L_a$ with
$L_a=\sum_{k:a(k)}2^{-s_k}$. No computability, disjointness or
private-update hypothesis is imposed on these masks.

## Exact index

**If even one $Y_a$ is algebraic of degree $d$, then $ρ$ is transcendental
of exact Mahler type $U_d$.** No such mask is known. In particular, this
is a sufficient condition for transcendence, not an unconditional proof.
The [Lean statement](DeletionExactTargets.lean) and
[proof](DeletionExact.lean) give both of the following bounds.

* At degree at most $d$, for every integer $M$ and arbitrarily large
  positive integers $H$, a polynomial $P$ over the integers of height
  at most $H$ satisfies $0<|P(ρ)|<H^{-M}$.
* For each $0≤e<d$, all sufficiently large integers $H$ and **every**
  nonzero integer polynomial of degree at most $e$ and height at most
  $H$, one has $|P(ρ)|≥H^{-(4d^2e+2d)}$.

Here height means maximum absolute coefficient. Thus $d$ is precisely
the first degree with infinite exponent, in the
[polynomial definition](deletion-family.md#a-stronger-necessary-condition-for-dependence).
There is no assertion that the finite exponents are optimal.

The [upper bound on the index](DeletionMaskField.lean) is more general.
Write $F=ℚ(L_a:a\text{ any mask})$. Any nonzero polynomial over $F$
of degree $d$ vanishing at $B$ forces transcendence of $ρ$ and infinite
exponent at degree at most $d$. In particular $Y_a∈F$ would make $ρ$
[Liouville](DeletionRational.lean). The polynomial algebra in the $L_a$
is a smaller object, already [excluded](deletion-family.md#excluding-polynomial-formulas-for-the-baseline).

Clear denominators over $F$ and truncate each difference through slot
$m_k$. The resulting coefficients tend to their true values, including
a **nonzero** leading coefficient. In the variable for $B$ substitute
$2^{k+1}T+r_k$, where $2^{s_k}r_k$ is integral and evaluation at $T=ρ$
gives the finite-deletion baseline $B_k$. The evaluation tends to zero
faster than every fixed power of $2^{-s_k}$. It is eventually nonzero.
Indeed choose $z≠ρ$ in $ℂ$ satisfying every rational polynomial that
vanishes at $ρ$. For algebraic $ρ$ choose another conjugate by
irrationality, and for transcendental $ρ$ there is no constraint.
At $z$ the substituted variable is $B_k+2^{k+1}(z-ρ)$. Dividing the
result by $2^{(k+1)d}$ gives a nonzero limit. This
[nonvanishing](DeletionSpecialization.lean) contradicts the integer
norm bound if $ρ$ is algebraic. Otherwise the
[integer specialization](DeletionSharpExponent.lean) of degree at
most $d$ and height $2^{O(s_k)}$ gives the infinite exponent.
For one algebraic reading apply this to its minimal polynomial
translated by $L_a$.

For the lower bound on the index put $β=Y_a$ and undo the first $k+1$
deletions. The [inverse comparison](DeletionInverse.lean) produces
$$
 x_k=\frac{2^{s_k}β-u_k}{2^{s_k+k+1}},\quad u_k∈ℤ,\qquad
 |x_k-ρ|≤4\,2^{-s_{k+1}} .
$$
Each $x_k$ has degree $d$. All conjugates are bounded uniformly, and
multiplication by $b2^{s_k+k+1}$ with fixed positive integer $b$
clears denominators in $ℚ(β)$. For $e<d$ one has $P(x_k)≠0$.
Taking the [integer norm](DeletionSeparation.lean) and
[transferring](DeletionNormBound.lean) back to $ρ$ gives
$$
 1≤C H^d 2^{2ed s_k} (|P(ρ)|+2^{-s_{k+1}}).
$$
Choose the [gap](DeletionHeightGap.lean) with
$2^{s_k}≤H^{2d}≤2^{s_{k+1}}$. For the first term the left inequality
bounds the product by $C H^{-d}$ if the asserted lower bound fails.
For the second, the right inequality gives
$C2^{2ed s_k-s_{k+1}/2}→0$. This [works at either end](DeletionGapBound.lean)
of every late gap, with no restriction to a height subsequence.

A related general result is [Bilu, Marques and Moreira, Theorem 3.1
and Remark 2.6, p. 8](https://arxiv.org/pdf/2505.20530#page=8).
Once transcendence is known, their gap principle applies to $x_k$.
In logarithmic Weil height $h(x_k)=O(s_k)$ by the denominator and
conjugate bounds. Eventually $h(x_k)>0$ since these bounded-degree
numbers converge to a transcendental limit. Taking
$w_k=s_{k+1}\log(2)/h(x_k)$ gives $w_k→∞$ and
$h(x_{k+1})=O(w_k h(x_k))$. Their theorem separates all other
bounded-degree approximants of degree at most $d$ by a fixed
exponent. The Lean argument uses direct polynomial bounds.

## Finite witness test

The inverse comparison needs a matching sequence of shifts.
For any given real candidate $β$, its digits must agree at every
non-slot position with the baseline. Conversely, if one binary expansion
agrees there, its slot digits specify a mask giving $β$. The exponent
condition on $ρ$ alone does not supply those digits.

Run `python3 -I -B research/check-deletion-height.py`. For each row, for **every**
mask $a$ and every nonzero integer polynomial $P$ satisfying **both**
bounds, the test gives $P(Y_a)≠0$. This includes noncomputable masks.
Height is the largest absolute coefficient, including the constant term.
The test allows the entire closed prefix interval, so it covers all
possible later mask bits.

| Degree at most | Height at most | Output bits | Prefix masks |
|---:|---:|---:|---:|
| 2 | $2^{3690}$ | 11138 | 64 |
| 3 | $2^{500}$ | 2048 | 64 |
| 4 | $2^{192}$ | 1024 | 32 |
| 6 | $2^{60}$ | 512 | 32 |
| 8 | $2^{40}$ | 512 | 32 |

The first six slots are $0,2,11,51,263,1589$ and the next is $11138$.
A prefix of length 11138 ends **before** that next slot. For each
prefix numerator $A$ of length $N$ use the closed interval
$[A,A+1]/2^N$. The [generator](../scripts/polynomial_height.py)
uses floating arithmetic only to search for integer rows. The
[certificate criterion](PolynomialHeightTargets.lean) requires an
invertible integer matrix with rows $(q,r_1,\ldots,r_d)$ satisfying
$H\sum_j|q x^j-r_j|<1$ throughout the interval. A vanishing polynomial
would have integral scalar product of magnitude less than one with
every row, forcing its coefficient vector to vanish.

The script checks interval endpoints by integer arithmetic and full
determinants, then separately rounds at the left endpoint using exact
fractions and checks rank modulo two. It compares trial division with
the segmented sieve. Controls include the positive root of $X^2+X-1$
inside a test interval and $1/2$ at both possible endpoints. The
Python computation is separate from the kernel proof. Neither method
excludes unbounded height or produces an algebraic reading.

## Quadratic kernel certificate

Run `bash research/check-deletion-height.sh` on the prepared Lean 4.36
checkout. The [target](DeletionWitnessTargets.lean) uses the
[integer coefficient vector](PolynomialHeightTargets.lean) of length
three, with the constant term first. It applies to **every** mask.
Only the degree-two row in the table has this Lean certificate.

The proof first [extracts prefixes](DeletionPrefix.lean) from the
[verified 12,288-bit prime input](PolynomialHeightPrimeInput.lean).
A strict bound on the original truncation error identifies its prefix
integer even though the input enclosure is closed. Reading pairs as
two-bit residues modulo four then [certifies](DeletionSlots.lean) the
seven least slots, including the absence of any earlier eligible pair
after each cutoff. Between successive slots a [block identity](DeletionBlocks.lean)
appends the unchanged input digits by integer shifts and subtraction.
The resulting [six-bit case split](DeletionIntervals.lean) covers every
mask and leaves its tail unrestricted.

The [offline generator](generate-deletion-height.py) writes three proposed
multipliers per interval to a private build directory. The kernel computes
each numerator from the six choices, reconstructs each matrix, checks
the exact determinant and both endpoint residuals with denominator
$2^{22276}$ by `decide +kernel`, then applies the
[interval criterion](DeletionCertificate.lean). No correctness assumption
on the floating-point search is needed. The temporary
`research.DeletionQuadratic` module contains the closed theorem
`RokickiConstant.SparseDeletion.quadraticMaskLaw_proof`. The launcher
checks its type again after stock kernel replay. The large generated
numerals are not tracked.

At `b02be1e` the author compiled the generated module on the prepared
overlay, ran stock kernel replay on it and independently imported its
closed theorem in a type check. Only `propext`, `Classical.choice`,
and `Quot.sound` appeared in the axiom report. Independent review
of the Lean extension is pending. The separate Python check and a
second quadratic verification using a direct determinant formula and
integer endpoint bounds passed independent review.

## Reproduction

Run `bash research/check-deletion-family.sh` on the prepared Lean 4.36
checkout. The exact-index chain through `b60cfc1` has author compilation
and standard-three axiom checks. Independent replay of the extension
is pending. The finite test is separate.

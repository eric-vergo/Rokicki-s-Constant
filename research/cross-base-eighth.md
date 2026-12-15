# Testing periods eight times an odd number

Authors: Eric Vergo, OpenAI Codex.

**Exploratory argument.** The [four-step proof](CrossBaseQuarterPeriod.lean)
covers periods dividing four times an odd number. The proposed extension
below would force $Q∣15A$ for $3ρ±F(1/4)=A/(2^tQ)$ whenever
$Q∣4^{8L}-1$ with $L$ odd. The [finite check](check-cross-base-eighth.lean)
runs in Lean. Neither the reduction nor the sufficiency of the finite check
has been verified by the kernel. The stronger order bound is pending review.

## Two simultaneous divisions

Take five predecessors $x_1,\ldots,x_5$ of $x_0=0$ in the fixed phase,
as in the [quarter-period argument](cross-base-irrationality.md#base-four-periods-dividing-four-times-an-odd-number).
Write $X_i$ and $Y_i$ for the base-two and base-four tails after removing $i$
digits. Write $X=X_0,Y=Y_0$. Identify each strictly interior periodic word
with its binary reading. The relation is $3X(x_{j-1})≡c+sY(x_j)$ modulo one.
The signed digit differences $x_j-x_{j+1}$ have respective periods
$4L,2L,L$ for $j=1,2,3$. The last binary difference lies on the
denominator $2^L-1$ grid, so $Y(x_4)-Y(x_5)$ does too. The odd-grid
lemma gives $x_3=x_4$ by the same argument as in the four-step proof.

Put $v=x_3$, $u=x_2$, $w=x_1$. Thus
$$
3X(v)≡3X(u)≡s(Y(v)-Y(w)),\qquad
3(X(v)-X(w))≡s(Y(v)-Y(u)).
$$
If $v=u$, the quarter-period collision theorem applied to $w,v$ gives
$w=v$. If $w=v$, the first equation makes $v$ an interior third, so
the phase already has denominator 15. In the other cases assume $v≠u$
and $v≠w$. Complement all three words if necessary to arrange
$X(v)-X(u)≡1/3$. Both equations retain the same sign under complementation.

Let $U_i=X_i(v)$, $R_i=\{X_i(v)-X_i(w)\}$, $e_i=i\bmod2$ and
$α_i=(1+e_i)/3$. Braces denote fractional part. The three bits in a letter
at position $i$ are
$$
r_i=[U_i<α_i],\qquad q_i=[U_i<R_i],\qquad p_i=[R_i≥1/2].
$$
The streams are periodic. Distinct interior periodic readings stay distinct
at every shift, hence $0<R_i<1$ and $R_i≠U_i$. In particular
$X_i(v)-X_i(w)=R_i-q_i$. Likewise $X_i(v)-X_i(u)=α_i-r_i$.
The latter signed difference is read from the digit differences of period
$2L$, so **$r$ has period $2L$**.

Subtracting the binary recursions gives
$v_i-w_i=p_i-2q_i+q_{i+1}$ and $v_i-u_i=e_i-2r_i+r_{i+1}$.
The fractional parts of the sparse differences therefore have successive
pairs of binary digits $(q_i,p_i)$ and $(r_i,e_i)$ respectively. This uses
the same sign comparison as [the wrap proof](CrossBaseThirdWrap.lean).
The sparse differences are nonzero, of magnitude at most $1/3$, with odd
denominators. A negative sign complements both bits. It follows that
the fractional parts of $3U_0$ and $3R_0$ have exactly these two paired
expansions, with identical sign selection. No expansion terminates.

## What the finite check must cover

An input block starting at $m$ yields two binary strings of double its
length starting at $2m$. To reconstruct the output letters, use
$K_j=⌊3U_j⌋$ and $H_j=⌊3R_j⌋$. At the beginning of the doubled block
allow each of the nine initial pairs in $\{0,1,2\}^2$. At position $j$
let $a,b$ be the next two fractional digits, one from each string.
Divide $2K_j+a$ and $2H_j+b$ by three. The remainders are $K_{j+1}$
and $H_{j+1}$. The second quotient is $p_j$. Moreover $r_j=[K_j<1+e_j]$.

If $K_j≠H_j$, then $q_j=[K_j<H_j]$. On a tie compare the two fractional
tails. Scan the block backwards, retaining the comparison to the right
when $a=b$ and replacing it by $[a<b]$ otherwise. Try both possible
comparisons beyond the block. This gives at most eighteen expansions of
a block of known starting parity. The procedure allows extra choices
when boundary data are inconsistent, which is harmless for exclusion.

Start with all 64 two-letter words and treat the signs separately.

1. For possible prefixes apply the expansion five times, starting at zero
   and retaining only outputs whose prefix of half their length equals the
   input. This gives a superset of the actual length-64 prefixes.
2. For windows starting at $8m$, apply the expansion three times, with
   either input parity at $m$ and even input parity at $2m,4m$. Drop
   the first two positions of each length-16 output and keep only the
   $r$ coordinates. This covers all length-14 words in $r$ starting
   at indices congruent to two modulo eight.
3. Each candidate prefix contains a length-14 word in $r$ at an index
   divisible by eight that is absent from the second set. If $L$ is odd,
   a positive multiple of $2L$ is two modulo eight, contradicting the
   period of $r$.

Run `lean --run research/check-cross-base-eighth.lean` on Lean 4.36.
The observed counts include all initial two-letter words, even those
that do not encode real tails.

| Sign | Prefixes | Length-16 windows | Distinct projected words | Latest first witness |
|---|---:|---:|---:|---:|
| +1 | 11 | 11,696 | 264 | 32 |
| −1 | 9 | 10,604 | 264 | 16 |

The next verification should derive the double-length rule afresh,
check its boundary comparison on all ties, and certify both exhaustive
set inclusions. The reduced denominator 15 remains outside the proposed
exclusion.

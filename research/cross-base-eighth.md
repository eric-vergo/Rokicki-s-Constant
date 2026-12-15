# Periods dividing eight times an odd number

Authors: Eric Vergo, OpenAI Codex.

The [generic theorem](CrossBaseEighthPeriod.lean) uses five predecessors.
Its [statement](CrossBaseEighthTargets.lean) requires arbitrarily long
runs of both digits. See the [index](verified-program.md#results-for-the-research-program)
for the current prime and review status.

With $x_0=0$ take $3X(x_{j-1})≡c+sY(x_j)$ modulo one for $1≤j≤5$,
where $X,Y$ read the same word in bases two and four. Signed digit
differences have periods $4L,2L,L$ for the first three adjacent pairs.
The odd-grid argument gives $x_3=x_4$. Set $w=x_1,u=x_2,v=x_3$. Then

$$
3X(v)≡3X(u)≡s(Y(v)-Y(w)),\qquad
3(X(v)-X(w))≡s(Y(v)-Y(u)).
$$

If $v=u$, the [two-word theorem](CrossBaseThirdCollision.lean) gives
$w=v$. Otherwise complement all three words if needed to make
$X(v)-X(u)≡1/3$. Suppose $w≠v$. At shift $i$ write $U_i=X_i(v)$,
$R_i=\{X_i(v)-X_i(w)\}$ and $e_i=i\bmod2$. The three bits are

$$
r_i=[U_i<(1+e_i)/3],\quad q_i=[U_i<R_i],\quad p_i=[R_i≥1/2].
$$

The [real-tail proof](CrossBaseEighthCoupling.lean) recovers the fractional
digits of $3U_0$ and $3R_0$ in pairs $(q_i,p_i)$ and $(r_i,e_i)$.
For a negative sign both pairs are complemented. Division by three runs
forward from two remainders. Ties in the comparison defining $q$ are
resolved backwards using one final comparison bit.

The [kernel checks](CrossBaseEighthCertificate.lean) find an eleven-bit
window in $r$ at an even start in the first 64 positions. It begins with
000101010 or 010101111, has 100000000 at offset one, or has 000101111
at offset two. None of these tests can succeed at a multiple of eight.
The [coverage proof](CrossBaseEighthCoverage.lean) starts with every
two-letter input at $2m$ except $r_{2m}=1,r_{2m+1}=0$, which doubling
excludes. Allowing either next right bit yields five letters at $4m$ and
eleven comparisons at $8m$. The signed digit period of $v-u$ gives $r$
period $2L$. For odd $L$, shifting by at most three periods moves the
window to a multiple of eight. Thus $w=v$, yielding the fifteenths grid.

The [standalone diagnostic](check-cross-base-eighth.lean) uses longer
windows and a different projection. It is outside the proof.

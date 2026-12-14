# What can a character matrix distinguish between embeddings?

Authors: Eric Vergo, OpenAI Codex.

The proposed two-point tensor puts its row index at 0 and its column index
at 1 on the real axis in the plane. The cut separates the indices. A shared
index of size $d$ gives the target $I_d$, of cost $w=\log_2 d$. A candidate
lower-cost family is $UV$ with $r$ intermediate coordinates. For every complex
assignment its rank is at most $r$, so its cut cost is at most $\log_2 r$ for
$r>0$. Each entry is a polynomial of degree two over the integers with
coefficient sum $r$. For $r=0$ use the constant zero family. One must also
check the bounds on the chosen parameters. This test asks for a gap in
rank cost **at high accuracy**.

## A complete orbit preserves every attainable error

For finite coefficients $β_i$ in a number field $K$ and an embedding
$ι:K\to\mathbb C$, set
$$
 A_{it}=ι(σ_t β_i),
$$
where $t$ enumerates all rational automorphisms of $K$. Replacing $ι$ by
$ι\circ τ$ sends $σ_t$ to $τσ_t$. This permutes the columns. In a normal
extension any two complex embeddings differ this way. The row Gram matrix
$AA^*$ stays fixed. The column Gram matrix is conjugated by a permutation.
Applying the permutation to each approximant, then undoing it, proves
equality of the sets
$$
 \{\|A-C\|_F:\operatorname{rank} C\le r\}
$$
at all embeddings, for every $r$. In particular, after identifying the two
index sets in a square example, the error to identity here plus the error to
a singular matrix there is at least one. Otherwise the transported singular
matrix would be within distance one of identity and hence invertible.
The argument applies at each size before any asymptotic conditions.

* For $β_u=ψ(u)$ and a character of order $h$ in $\mathbb Q(ζ_h)$, the
  reduced-residue rows have entries $ι(ψ(u))^t$, $t\in(\mathbb Z/h)^×$.
  Modulo eleven with $h=5$ this matrix has ten rows and four columns.
* For the four [trace readings modulo eleven](higher-order.md#traces-of-the-conjugate-power-values),
  use $β_j=ζ_5^j$, $0≤j≤3$. The square coefficient matrix has entries
  $ζ_5^{jt}$ for $t=1,2,3,4$. Its row Gram matrix is $5I-\mathbf1\mathbf1^*$,
  since every off-diagonal sum is $-1$. Thus its least singular value is
  one. Its Frobenius distance to rank at most three is exactly one.
  Indeed a unit kernel vector of an approximant proves the lower bound,
  and removing the image of a least right singular vector attains it.
  The automorphism $ζ_5\mapsto ζ_5^2$ cycles the columns $1,2,4,3$.
* For a noncyclic example the units modulo sixteen are uniquely
  $(-1)^a3^b$, $a\bmod 2$, $b\bmod 4$. The character indexed by $(s,t)$
  takes value $(-1)^{as}i^{bt}$. The four real characters have singleton
  orbits. For each $s$ the pair $t=1,3$ contributes a trace basis $1,i$.
  In this ordering the eight-by-eight trace coefficient matrix consists
  of four scalar blocks $[1]$ and two blocks
  $\left(\begin{smallmatrix}1&1\\ i&-i\end{smallmatrix}\right)$.
  Conjugation exchanges the columns in both pairs. The row Gram diagonal is
  $1,1,1,1,2,2,2,2$. The [count of six orbits](CharacterSubgroupSixteen.lean)
  also follows from the cyclic-subgroup calculation.

These are matrices of **finite coefficients**. Ordinary complex conjugation
commutes with convergent prime sums. A general field embedding has no such
continuity argument and a numerical reading may even lie outside its domain.
Permuting the weights alone can change a contraction with a fixed vector.
For example take the vector supported at $t=1$ with value one. Its second
trace coordinate changes from $ζ_5$ to $ζ_5^2$. This test gives no further
field exclusion for the actual readings.

[General Lean proof](CharacterMatrix.lean) · [Character and identity tests](CharacterMatrixApplications.lean) ·
[Normal fields and rational prefixes](MatrixSeparation.lean).

## One retained column and the price of amplification

For $β=1+ζ_5$, retain only $σ_1$. The squared Frobenius errors to rank zero
are now $(3+\sqrt5)/2$ and $(3-\sqrt5)/2$ at the two complex places, since
$|1+ζ^t|^2=2+ζ^t+ζ^{-t}$. This defeats the permutation argument.
Writing $φ=(1+\sqrt5)/2$, the two absolute values are $φ$ and $φ^{-1}$.
The coefficient is a unit since $Φ_5(-1)=1$. Its $n$th power has error
$φ^{-n}$ to zero at the small place but grows at the distinguished one.

One can repair the distinguished approximation. Put
$u=(1+ζ)(1+ζ^{-1})$ and $x_n=u^n/(1+u^n)$ for $n≥1$. The two values of $u$
are $φ^2,φ^{-2}$. Both the error to one at the first place and the error to
zero at the second are $1/(1+φ^{2n})$. Multiplying the identity by $x_n$
gives a matrix of any fixed size, with both errors multiplied by $\sqrt d$.
Write $Q_n=\log_2(1+φ^{2n})$. The second place has weight $1/2$.
Since $u$ is a unit and both archimedean images of $x_n$ are below one,
the exact size is the normalized log norm of the denominator ideal.
$$
 H_n=\tfrac12\big(Q_n+\log_2(1+φ^{-2n})\big).
$$
Thus the ratio of weighted scalar precision to size approaches one from
below. Already $n=1$ gives $x_1=(5+\sqrt5)/10$, its conjugate
$(5-\sqrt5)/10$, and $H_1=\tfrac12\log_2 5$.

More generally let $S$ be selected infinite places, with total local degree
divided by the field degree equal to $λ$. For any nonzero algebraic scalar
$x$ satisfying $|x|_v≤2^{-Q}$ there, the absolute logarithmic Weil height in
bits satisfies
$$
 λQ ≤ h(x^{-1})=h(x) ≤ \operatorname{size}(x) ≤ H.
$$
The first inequality keeps only the selected places. The last comparison
uses the archimedean maximum in the paper in place of the weighted average.
Also $h(x^n)=nh(x)$. The result allows varying fields and degrees. For a
matrix approximating zero take any nonzero entry. A joint denominator
clears that entry as well. Hence even with normalization, $λQ≥H/g^4$ is
impossible for $0<g<1$ and $H>0$.
[Lean statements](ScalarHeightTargets.lean) · [Height and precision proof](ScalarHeight.lean).

## Direct matrix attempts for an algebraic ρ

A rational matrix of prime prefixes is identical at all embeddings. More
generally, if the two embedded matrices are $A,B$ and
$\|I-A\|_F+\|B-C\|_F<1$, then $A-B+C$ is invertible. Consequently
$d≤\operatorname{rank}(A-B)+\operatorname{rank} C$. For $R+ρM$ with
rational $R,M$, a rank drop by $k$ requires $\operatorname{rank}M≥k$.
[Lean proof](MatrixSeparation.lean).

A determinant calculation gives a broader obstruction for this **square
identity target**. Let the joint size of the algebraic $d$-by-$d$ matrix
$T$ be at most $H$, with archimedean maximum $A$ in bits and finite part $F$.
Suppose one embedding has error less than one to identity. Then $\det T≠0$.
At places of weight $λ$ let $T=C+E$, with $\operatorname{rank} C≤r<d$
and $\|E\|_F≤2^{-Q}$ for $Q≥0$. Set $k=d-r$. In the column expansion of
the determinant, every surviving term uses at least $k$ columns of $E$.
All entries of $C$ have modulus at most $2^{A+1}$. The Leibniz formula
therefore gives
$$
 |\det T|_v ≤ 2^d d!\,2^{d(A+1)} 2^{-kQ}.
$$
At all other infinite places the same bound holds with $Q=0$. The finite
contribution to the weighted logarithm of the determinant is at most $dF$
by the ultrametric inequality. Summing and using the product formula gives
$$
 λQ ≤ \frac{dH+2d+\log_2(d!)}{k}.
$$
For $r≤d2^{-g}$ and $0<g≤1$, convexity gives $k≥dg/2$. Hence
$λQ≤2(H+2+\log_2 d)/g$. Since $\log_2 d$ is at most polynomial in $J$,
$H≥P$ is superpolynomial, and $g\to0$, the required $H/g^4$ eventually
exceeds this upper bound. This argument applies to a square, nonsingular
flattening. It does not settle the variant using a nearby integral tensor
congruent to the target when nonsingularity of the algebraic approximation
is unknown.

## Scope of the transfer test

The pinned [size and weights](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L5827-L5843)
and [archimedean Theorems 16.4–16.5](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L5931-L6085)
use base-two logarithms. For the direct target the distinguished error must be
at most $2^{-P^{1/5}}$. Certificates of cost at most $w+1$ at every embedding
and cost at most $w-g$ for the selected approximants must satisfy the
[uniform polynomial and parameter bounds](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L5693-L5713).
The one-cut version measures cost by logarithmic rank. All the obstructions
above precede the construction of those certificates. The determinant
estimate and the explicit fifth-root and modulo-sixteen computations are
mathematical deductions. The linked Lean files cover the indicated general
matrix and scalar statements. No new transcendence claim follows.

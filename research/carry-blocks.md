# Four weighted prime blocks

Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra).

## What would suffice

Read the odd primes from 3, starting at index 0, with digit 1 for
residue 3 modulo 4. Write $F_b=\sum d_i b^{-i-1}$ and $W_i$ for the
integer with the $L$ digits starting at $i$ in radix $b$. For one fixed
$C$, seek arbitrarily large $z$ with
$$
u<v<w<z\le CL,\qquad |3W_z+W_w-2(W_u+W_v)|\le b^{\lfloor L/4\rfloor}.
$$
Overlap and adjacent starts are allowed. At $b=2$ this would prove
transcendence of $ρ$. At $b=4$ it would prove transcendence of $F_4$,
hence also of $ρ$ **if** $F_4=r+sρ$ with rational $r,s$.
[Lean statement](CarryBlockTargets.lean) and [proof](external/CarryBlock.lean).
Neither the affine relation nor the existence of the hits is known.
A polynomial upper bound on the number of distinct words from an
affine relation alone gives no pigeonhole proof at this scale.

Indeed $Δ=3b^z+b^w-2(b^u+b^v)$ lies between $b^z$ and $b^{z+2}$.
In particular no zero multiplier can generate these collisions.
Completing the words by their tails costs at most four, giving
$\|ΔF_b\|_{\mathbb R/\mathbb Z}\le b^{-\lfloor L/4\rfloor}$ for $L\ge4$.
The [mixed approximation](CarryBlock.lean) charges the numerator
and uses four powers supported on the primes dividing $b$.
The fixed exponent $1/(7C+2)$ suffices.

## Restriction for actual primes

Clear an affine relation as $BF_b=A+Mρ$ with integer $A,B$, $B\ne0$,
and positive integer $M$. The binary case uses $A=0,B=M=1$.
[Lean](CarryOrderTargets.lean) gives
$\|MΔρ\|_{\mathbb R/\mathbb Z}\le |B| b^{-\lfloor L/4\rfloor}$.
For every fixed $C'$ and all sufficiently large $L$, write
$MΔ=q2^s$, $q$ positive odd. If $s\le C'L$ and $|B|\le 2^{\lfloor L/16\rfloor}$,
every positive $P$ with $q\mid 2^P-1$ satisfies
$$
P\gg_{C'} p^{1/6}/(\log p)^8,\qquad p=\operatorname{oddPrime}(s+\lfloor L/16\rfloor).
$$
This [closed result](external/CarryOrder.lean) is uniform even in
the affine data. For fixed $b,M,B$ the size bound on $Δ$ guarantees
the valuation restriction at early starts, with a suitable $C'$.
At $b=4$ the resulting binary positions are $2u,2v,2w,2z$ with
coefficients $M(-2,-2,1,3)$. Clearing a slope gives a modular
near hit, which can carry across a word boundary.

## Prime control

Run `lean --run research/check-carry-block.lean`. For each $4\le L\le16$
it counts **exact** hits for all strictly ordered quadruples among
256 starts, using up to 15 guard digits. A direct four-loop count
checks the faster method on the first 18 starts. Length 12 gives
14,488 binary and nine sparse hits. Length 16 gives 898 and zero.
At starts $43,90,170,208$ and length 12 the sparse values are
$1392913,5587217,1118484,4280592$. Both sides equal $13960260$.
The binary values $1941,3989,1366,2516$ give residual $-2946$.
Their six sums of distinct pairs are spaced at least 575 apart,
above the binary tolerance 8. This comparison concerns those four
starts only. No finite count verifies recurrence.

## Separation on auxiliary streams

[Lean verifies](CarryTile.lean) the following finite facts. For the five
rows
$$
(0,0,0,0), (0,2,3,1), (1,1,1,1), (1,1,2,0), (1,3,0,2)
$$
read each entry in two binary digits. Reinterpreting those digits in
base four makes every row satisfy the weighted equality. For arbitrary
real $x,A,B,C,D$, if $x+Aa+Bb+Cc+Dd$ is within $ε$ of an integer
on every row $(a,b,c,d)$, each of $4A,4B,4C,4D$ is within $22ε$
of an integer. This last test uses the ordinary binary values.

The following argument is on paper. For every dyadic $H\ge2$ fill
$[4H,8H)$ in four lanes of length $H$. Each aligned two-bit column
independently receives a uniform choice among the five rows and their
bitwise complements, with multiplicity. The initial eight digits may be
arbitrary. Concatenation gives exact sparse hits at every such length,
and the stream is balanced almost surely. Indeed within each lane
the two-bit counts are independent bounded variables with mean one.
A maximal variance inequality bounds the probability of a prefix
deviation above $ηH$ by $O(1/(η^2H))$ for each fixed $η>0$.
Sum over dyadic shells and let $η$ decrease to zero.

Almost surely this binary value $x$ avoids, for each fixed positive
integer $k,C$, all sufficiently long modular binary word hits with
coefficient absolute sum at most $k$, starts at most $CL$ and nonzero
multiplier $S=\sum c_i2^{u_i}$. A hit within $2^{L/4}$ modulo $2^L$
would imply
$\|Sx\|\le 2^{-3L/4}+k2^{-L}$ by including the tails.
Split coefficients into unit signs, cancel opposite signs, and combine
duplicates by carrying. The resulting distinct signed powers number
at most $k$, with largest position $z\le CL+\lceil\log_2 k\rceil$
(at most $k$ original terms supply each carried term).
Thus $2^{1-k}\le |S|2^{-z}\le2$ by summing the smaller powers.

For each $8\le j\le L/2$, the signed sum of the first $K$ bits of
the shifted tails at the resulting positions plus $j$ must be within
$2k2^{-K}$ of an integer for sufficiently large $L$. Choose $K$ fixed
with $66k2^{-K}<2^{-k-8}$. Focus on the two-bit cell starting at
$z+j+h$ for $h=8$ or $9$ chosen to start on an even index.
Fix every other random column. If all five rows of this column pass
the truncated test, the **exact** sum is within $3k2^{-K}$ of an
integer in each case. Modulo one use $2^j Sx$, an affine function
of the four binary entries. The focused coefficient is
$A_*=S/2^{z+h+2}$, regardless of the other lane positions.
Then $2^{-k-8}\le|4A_*|\le1/128$, contradicting the finite test.

Each truncated test therefore passes with probability at most $9/10$.
It uses at most $kK$ columns, each entering at most $8kK$ tests since
a column supplies eight physical digits. Greedy selection leaves
$\gg_k L$ tests with disjoint columns, hence independent. The resulting
exponential bound beats the polynomial count of signed multipliers.
Summability and a countable intersection give the assertion even
for growing spacings. In particular ordinary early binary pair-sum
hits with nonzero multiplier are absent eventually. This argument
does not construct an affine example. In fact the same probability
bound excludes $\|Sx\|\le c2^{-L/2}$ by taking $j\le L/4$
for any fixed positive integer $c$. Applied to $S=MΔ$ at the sparse
hits this excludes a fixed nonzero rational affine slope in the model.

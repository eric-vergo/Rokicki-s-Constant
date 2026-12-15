# One weighted prime count for Erdős problem 251

Authors: Eric Vergo, OpenAI Codex.

The [finite recurrence](GapIntensity.lean), [uniform pair sieve](PrimePairUniform.lean),
[deviation bound](PrimePairBand.lean) and both implications below have
Lean 4.36 proofs. **The required upper estimate is open.** No prime-gap
distribution conjecture or positive proportion of large gaps enters
the deterministic implications.

## The remaining estimate

Count all primes from $p_0=2$ and set $S=∑_{i≥0}p_i/2^{i+1}$.
Fix a positive integer $b$. For starts $N≤i<2N$ define
$$
 g_i=p_{i+1}-p_i,\qquad D=2^L,\qquad
 R_i=D-\left(b∑_{j<L}2^{L-1-j}g_{i+j}\bmod D\right).
$$
The representative of zero is $D$. Put $x=\log N$, $c=1-2^{1-k}$ for
$k≥2$, $H=⌊cx⌋$, and
$$
 w_i=(c-R_i/(bx))_+^k,\qquad
 M_i=\#\{p\text{ prime}:p_{i+L}<p≤p_{i+L}+H\}.
$$
Here $u_+=\max(u,0)$. Every weight is known when the anchor $p_{i+L}$
is reached. Write $W=∑w_i$ and $F=∑w_iM_i$ over this shell.

[**Sufficient condition.**](PrimePairBand.lean#L136-L144)
For every $b≥1$, for arbitrarily large fixed integers $k$, find a
function $L=L(N)$ and $δ>0$ such that $L/N→0$, $x/D→0$, and for
every $ε>0$, at arbitrarily large $N$,
$$
 F≤(1-2^{-k}-δ)W+εN. \tag{1}
$$
This implies $S$ irrational. The depth and saving can depend on $b,k$
and are fixed before $ε$. It suffices to use positive $δ<2^{-k}$.
The argument also works on paper with $M_i$ replaced by
$\mathbf1_{M_i>0}$ throughout. The count formulation permits a linear
sum over shifts at the next step.

There is no positive-mass assumption in (1). For a given $b,k$,
$W=o(N)$ on a subsequence would itself violate the rationality
lower bound below at sufficiently large fixed $k$. On such shells
(1) is automatic even for the unbounded counts of actual primes, by
the [second moment](#small-mass-and-unbounded-counts). Where $W/N$
stays bounded below, the assertion asks for a strict saving relative
to $1-2^{-k}$ in the weighted average count.

## Correlation in prime positions

Let $\Lambda(n)=\log p$ for powers $n=p^j$ with $j≥1$, and zero
otherwise. For $p=p_{i+L}$ put $W_b(p)=w_i$. The following
[one-sided estimate](GapMangoldtTargets.lean) with the same quantifiers
suffices:
$$
 \sum_{1≤h≤H}
 \sum_{\substack{p\text{ prime}\\p_{N+L}≤p<p_{2N+L}}}
 W_b(p)\big(\Lambda(p+h)-1\big)
 ≤ \big((2^{-k}-δ)W+εN\big)\log N. \tag{2}
$$
Indeed every counted prime contributes at least $\log N$, since
$p≥p_N≥N$. Prime powers only increase the sum before centering.
Thus $F\log N$ is at most the left side plus $HW$. The inequality
$H≤(1-2^{1-k})\log N$ gives (1), including its sign and constant.
[Lean implication](GapMangoldt.lean)

The difficulty is the dependence of $W_b(p)$ on the actual preceding
$L$ consecutive gaps. PNT in a fixed progression does not evaluate
this sum. The unweighted pair upper bound below controls a band of
shifts but gives neither the needed coefficient nor an estimate
relative to this particular weight. Even an estimate on all prime
anchors together can leave a large bias at low-price anchors. A
possible falsification is a fixed $b$ for which this bias persists
at every allowed depth on all sufficiently large shells. Finding
a finite excess at one choice of $L$ does not do that.

## Why rationality forces a high count

With the [tail notation](gap-mean.md#exact-obstruction-and-scale) put
$Y_i=G_{i+L}/x$, $u_i=(c-Y_i)_+^k$ and
$U=∑G_{i+L}=T_{2N+L}-T_{N+L}$. If $bS$ is integral, $bG_{i+L}$
is $R_i$ plus a nonnegative multiple of $D$. Therefore $w_i≥u_i$
and the two agree unless $bG_{i+L}>D$. There are at most $bU/D$
exceptional visits. At an empty forward interval, $g_{i+L}>cx$
and $Y_{i+1}=2Y_i-g_{i+L}/x$, so $u_{i+1}≥2^k u_i$.
At every start this gives
$$
 w_i≤ w_i\mathbf1_{M_i>0}+2^{-k}w_{i+1}+ bG_{i+L}/D.
$$
Summing with the terminal boundary bounded by one proves
$$
 (1-2^{-k})W≤F+1+bU/D.
$$
[Finite proof](GapIntensity.lean#L76-L111) This holds for every positive
scale $x$. The Lean law takes $b$ to be the reduced denominator of
the proposed rational value. The same argument works on paper for
any positive integer multiple. For $x=\log N$ the last two terms
are $o(N)$ under the stated depth conditions since $U∼N\log N$.

## Why the weights cannot disappear under rationality

The [uniform pair theorem](PrimePairBandTargets.lean) gives constants
$C,A>0$ independent of the shift, such that for **all** sufficiently
large $X$ and **every** integer $h≥1$,
$$
 \#\{p<X:p,p+h\text{ prime}\}\log^2 X≤CX V(h),\quad
 V(h)=∑_{d∣h}d^{-1/2},\qquad
 ∑_{a<h≤b}V(h)≤A(b-a+\sqrt b).
$$
Here $0≤a≤b$ are integers. These are existence bounds without optimized
numerical constants. Start from the [finite tuple sieve](PrimeTupleUpperBound.lean)
and its squarefree denominator with primes through 8 removed. For
the pair $0,h$ additionally remove primes dividing $h$. At each
remaining prime the two shifts give distinct residue classes,
regardless of the size of $h$. Split each old squarefree divisor $d$
into $m=\gcd(d,h)$ and $e=d/m$. The new support contains $e$, and
$2^{ω(m)}≤\sqrt m$ since each prime factor is larger than 8. Thus
the old denominator is at most $V(h)$ times the new one.
[Denominator proof](PrimePairSupport.lean) For the interval sum count
multiples of $d$ by $(b-a)/d+1$, then use convergence of
$∑d^{-3/2}$ and $∑_{d≤b}d^{-1/2}≤2\sqrt b$.
[Loss proof](PrimePairLoss.lean)

With $X=p_{2N}≤4N\log N$ eventually and
$γ=\min(1,1/(32CA))$, at most half the shell satisfies
$|g_i/\log N-1|<γ$. Indeed the floor endpoints of the candidate band
give $b-a+\sqrt b≤4γ\log N$ eventually, and $\log X≥\log N$.
Consequently
$$
 \sum_{N≤i<2N}\min(1,|g_i/\log N-1|)≥γN/2.
$$
[Proof for actual consecutive primes](PrimePairBand.lean#L71-L134)

Under rationality put $d=1-c$. Since $w_i≥u_i$,
$|Y_i-1|≤Y_i-1+4d+2w_i/d^k$. This follows by splitting at
$Y_i=1-2d$. By the gap recurrence the displayed sum of capped
deviations is at most
$$
 3\big(U/x-N+4dN+2W/d^k\big)+1+L.
$$
The boundary cost comes from shifting by $L$ starts and then by one.
Thus for every sufficiently large **fixed** $k$, $W≥η_k N$ eventually
with some $η_k>0$. For example the proof permits
$η_k=γd^k/32$ once $d<γ/200$.
[Finite estimate](GapWeightMass.lean) · [Limit and contradiction](GapIntensityLimit.lean)
Choose $ε<δη_k/2$ in (1) to contradict the forced count.

## Small mass and unbounded counts

For all large $N$, uniformly in $0≤L≤N$, $k,b$ and $a≤\log N$, the
[Lean second moment](PrimeTripleMoment.lean) gives an absolute $C$ with
$$
 \sum_{N≤i<2N}\#\{p\text{ prime}:p_{i+L}<p≤p_{i+L}+a\}^2 ≤ CN,\qquad
 F^2≤CNW.
$$
The second inequality uses Cauchy and $0≤w_i≤1$. Thus
$F/N≤\sqrt{CW/N}$. In particular $W=o(N)$ along a subsequence
implies $F=o(N)$ there. This resolves the small-mass case of (1)
for these primes. For $W≥ηN$ the upper bound on $F/W$ is only
$\sqrt{C/η}$, which does not supply the needed coefficient.

Here are the ingredients. Put $V_3(h)=∑_{d∣h}d^{-3/4}$.
For all large $X$ and all $0<h<j$, the [uniform sieve](PrimeTripleUniform.lean)
bounds the number of triples $p,p+h,p+j$ with $p<X$ by
$$
 \ll \frac{X}{\log^3 X} V_3(h)V_3(j)V_3(j-h).
$$
First remove the primes through 81, then remove primes dividing
each difference separately. The [squarefree splitting](PrimeTripleSupport.lean)
at each step costs at most $V_3$ since $3^{ω(m)}≤m^{1/4}$ on
the remaining squarefree factors. For $Z=∑_{d≥1}d^{-5/4}$, Cauchy gives
$V_3(h)^2≤Z∑_{d∣h}d^{-1/4}$. Summing over $h≤H$ costs at most
$Z^2H$. Applying $uv≤u^2+v^2$ to $u=V_3(h)V_3(j)$ and $v=V_3(j-h)$
bounds the [sum over $0<h<j≤H$](PrimeTripleLoss.lean) by $O(H^2)$.
For a window with $m$ later primes use $m^2≤1+4\binom m2$.
The [unordered pairs](PrimeTripleCount.lean) are counted by those
triples with $X=p_{3N}≤6N\log N$ eventually, $H≤\log N$. This
gives the bound on every shell, without assuming rationality.

On paper the same bound shows (1) and (2) are equivalent with the
stated quantifiers. Put $X=p_{3N}+H$. The log of each counted prime
is $\log N+O(\log\log N)$, uniformly, and $F=O(N)$. There are at
most $\sqrt X\log_2 X$ proper prime powers up to $X$, each counted
at most $H$ times with weight at most $\log X$. Their contribution
is $o(N\log N)$. After subtracting $HW$ and dividing by $\log N$,
the left side of (2) becomes $F-cW+o(N)$. Use $ε/2$ in (1) for the
reverse direction. The precise [Lean comparison](GapMangoldt.lean)
only needs (2) implies (1).

## Measuring the spread of long gaps

Here is an alternative to the first-count method. Use the
[signature classes](gap-prediction.md#one-future-gap) of sizes $s_C$,
and count $h_C$ visits followed by a gap $>2a$. Write $H_*=∑ h_C$,
$α=H_*/N$ and $U=∑G_{i+L}$. Under $bS$ integral, every $η≥0$ satisfies
$$
 ∑_C\min(ηs_C,h_C)≤\max(η/a,b/D)U.
$$
Split at price $R_i/b=a$. Above this price each visit costs at least
$a$ and at or below it each hit costs at least $D/b$. The cap
$η=ba/D$ charges the two alternatives at equal rates. Taking
$η=α$ instead gives
$$
 H_*(1-\mathrm{TV})≤\max(α/a,b/D)U,\qquad
 \mathrm{TV}=\frac{∑_C|h_C-αs_C|}{2H_*}
$$
when $H_*>0$. This is the total variation distance between the
distributions of the preceding signature at a uniformly chosen hit
and at a uniformly chosen visit. [Exact Lean bounds](GapSpread.lean)
For $2a=A\log N$, fixed $A>2$, $α$ bounded below, $L=o(N)$ and
$D/\log N→∞$, rationality forces $\mathrm{TV}≥1-2/A-o(1)$.
The cap test permits all $η$, including unequal hit rates across
classes. This variation test only uses the global hit rate.

For $L≥1$ and late prime anchors, $z_i=(A_{i,L}÷2)\bmod Q$ with
$Q=D/2$ indexes all possible signatures since all these gaps are
even. Write $e(t)=e^{2π\mathrm{i}t}$ and $u_i=\mathbf1_{g_{i+L}>2a}-α$.
By finite Parseval and Cauchy,
$$
 \mathrm{TV}≤\frac1{2H_*}
 \left(∑_{r=1}^{Q-1}\left|∑_i u_i e(rz_i/Q)\right|^2\right)^{1/2}.
$$
The zero frequency vanishes. The CLI computes this right side from
$Q∑_C(h_C-αs_C)^2$ under the square root. For the control it uses
all $D$ possible signatures because those gaps need not be even.
At the largest shell and $A=3$ with empirical mean scale, TV was
0.193692 versus 0.923177 for the control. The prime Fourier upper
bound was 0.242221. The finite TV inequality excluded through 6.
A bound on these exponentially weighted **consecutive** prime
packets is an additional analytic target. The sieve above uses only
pairs of primes with a given difference and supplies no such estimate.

## Scope and controls

These consequences also apply to the [sparse rational models](gap-sparse-model.md)
on replacing future prime counts by actual counts of later entries.
They preserve the growth scale, and the capped deviation changes by
$o(N)$ because only $o(N)$ gaps in a shell are edited. Formula (2)
is genuinely about primes. Testing $\Lambda$ on model integers would
not count their later entries.

On paper the criterion asks for more than irrationality in this
general class. Begin with the [sum-four control](gap-prediction.md#checks).
Increase a single entry by one at each of an infinite sequence of
indices $n_j$ with $n_{j+1}>n_j^2$ and outgoing gap at least two.
There are arbitrarily late such indices by the growth law. This
strictly increasing sequence has Liouville sum
$4+∑_j2^{-n_j-1}$ by direct truncation. Each shell and its extender
of length $L=o(N)$ see at most one late edit. At most $L+2$ weights
or nonempty indicators change, so the weighted nonempty lower bound
and positive mass survive for $b=1$. The count is at least this
indicator. Hence (1) fails even though the sum is irrational.

There is also a direct orbit limitation. Suppose for one fixed $b$
that, for every $J=o(N)$, only $o(N)$ starts have a switch between
the first $J$ binary digits of $\{2^i bS\}$. Take $J=L+2$.
At every other start the phase lies within $1/(4D)$ of an integer.
Since $DG_i=A_{i,L}+G_{i+L}$, the terminal $bG_{i+L}$ is then within
$1/4$ of $R_i$ modulo $D$. Outside $o(N)$ further starts,
$2≤bG_{i+L}≤D/2$ by even gaps and the shell budget. Thus ordinary
distance to $R_i$ is at most $1/4$ there. The fixed-power weights
differ from $u_i$ by $O_k(1/(bx))$ at those starts. The preceding
mass and nonempty arguments still apply with $o(N)$ total error.
Consequently success would require positive shell coverage by
sublinear neighborhoods of switches for every $b$ along some
subsequence. This argument does not require positive switch density.

A separate route to conditional long gaps uses
$f(t)=e^{t-A}\mathbf1_{0≤t≤A}$. With $T$ the next scaled gap and
$Z$ the sum of $f$ over all future scaled prime distances,
$Z-\mathbf1_{T≤A}e^T Z_{\rm next}^{(A-T)}=\mathbf1_{T≤A}e^{T-A}$
when the second sum uses the same $e^{t-A}$ with cutoff $A-T$.
Adding $\mathbf1_{T≤A}\int_0^{A-T} f(T+s)ds$ gives the nonempty
indicator exactly. This is only an identity. Bounding the two
first-count errors separately would need the shifted past event and
the immediately preceding gap. A bound on their difference alone
just reformulates the desired void probability.

## Reproduction

Run `python3 -I -B research/check-gap-intensity.py`. The CLI uses
$x=(p_{2N+L}-p_{N+L})/N$ or its model counterpart to make every
comparison rational. This finite scale has the same asymptotic ratio
to $\log N$, but no substitution in (1) is being inferred. At
$N=262144,L=12,b=1,k=5$ the weighted fractions and means were

| Stream | $W/N$ | Weighted nonempty fraction | $F/W$ |
|---|---:|---:|---:|
| Primes | 0.000270375 | 0.594043 | 0.800982 |
| Sum-four control | 0.00491734 | 0.998646 | 2.110463 |

All 54 finite comparisons with the explicit error term were
inconclusive. For a [hand check](check-gap-intensity.py) use $N=8$,
$x=8$, $L=k=3$, $b=1$. The eight packet numerators are
$34,24,34,24,22,34,38,34$. Only the anchors 53 and 61 have positive
weight, each $1/8$. Both windows of length six contain exactly one
prime at the **included** endpoint, 59 and 67 respectively.

Run `bash research/check-gap-intensity.sh` for 115 Lean 4.36 modules,
including direct callers of the generalized sieve, and 46 axiom
checks. The statements are in [GapIntensityTargets](GapIntensityTargets.lean),
[PrimePairBandTargets](PrimePairBandTargets.lean),
[GapMangoldtTargets](GapMangoldtTargets.lean) and
[GapSpreadTargets](GapSpreadTargets.lean), with second moments in
[PrimeTripleTargets](PrimeTripleTargets.lean). The controls, orbit
limitation and exponential-weight identity are on paper.

## Finite collision control

Run `python3 -I -B research/check-gap-entropy.py` for the
[packet test](GapPacketCollisionTargets.lean). At $N=8$ the depth
is eight and the period is one. For starts $8,…,15$ the numerators
are $1202,870,1234,936,850,1194,1368,1206$. Adding 64 and dividing
by 256 with downward rounding gives $4,3,5,3,3,4,5,4$, hence collision
probability $(3^2+3^2+2^2)/8^2=11/32$. The reported score multiplies
this by $\log N$. Entropies use natural logarithms.

The rational control starts at $x_0=2,x_1=3$. On each dyadic shell
$N≤i<2N$ repeat the even values $G_i=4,6,…,2(M+1)$ with respective
multiplicities $M,M-1,…,1$, where $M=\max(1,⌊3\log N/2⌋)$.
Fill the remainder with fours. Set $x_{i+1}-x_i=2G_i-G_{i+1}$ for $i≥1$.
All jumps in $G_i$ are at most two upwards, including seams, so the
entries increase. Since $G_i=O(\log i)$, the recurrence telescopes to
sum $(2+3+4)/2=9/2$. A full cycle has mean $2(M+5)/3$ and collision
probability $2(2M+1)/(3M(M+1))$. The incomplete cycle costs
$O(M^2/N)$ in shell mass. Thus the unconditioned true-tail score on
these shells tends to $8/9$, but the mass at four is of order
$1/\log N$, violating the [quadratic estimate](GapSmallTail.lean).
This sharpness check is on paper. It gives no prime liminf estimate.

## Past signature rank

At a terminal start $N≤i<2N$ use $s_i=A_{i-L,L}\bmod 2^L$.
This reads only preceding gaps, with no tail rounding.
For the [single short test](GapRankTargets.lean) take
$m=1+⌊\log_2⌊\log_2 N⌋⌋$, $L=m+1$ and
$U_N=(⌊\log_2(m-1)⌋)!$. The CLI calls this row `short`.
Rows marked `past` use $T_N=(m-1)!$ instead and vary $L$.

Within each phase $i\bmod U_N$ sort the nonzero signature counts
$n_0≥n_1≥⋯$. The cheapest total rank is $∑_j j n_j$. Indeed, giving
every visit the smallest rank used for its label preserves decoding,
unused ranks can be compressed, and any inversion can be swapped
without increasing cost. Equivalently twice the cost equals
$∑_{j,k}\min(n_j,n_k)-∑_j n_j$ by counting ordered pairs.
Add phase costs and divide by $N\log N$. The CLI truncates downward
to six decimals and checks the sorted code, the double sum and all
permutations in classes of up to seven labels.

For $N=8$, $L=3$, $U_N=1$, use the primes from 13 through 53.
The first residue is $4·4+2·2+4≡0\pmod8$. Advance by doubling and
adding each new gap, obtaining $0,6,6,2,0,2,0,6$. Counts $3,3,2$
give total rank 7 and score $7/(8\log 8)=0.420786…$.
At $N=262144$, $L=6$, $U_N=2$, the prime score is $1.148282…$,
versus $0.454180…$ on the rational control. These are finite checks.

Under rationality the terminal half-integer code $⌊G_i/2⌋$ determines
the signature in each phase for all large $N$. The quadratic small-tail
estimate lets one move a sparsely occupied initial interval of that
code to the back of a fixed multiple of $\log N$ ranks, saving a
positive multiple of $N\log N$. Thus a limsup of at least $1/2$
would suffice. [Unconditionally](GapRankLower.lean), the mean rank
eventually exceeds $(\log N)^s$ for every fixed $s<1$. The proof
recovers blocks of ordinary gaps from consecutive signatures by
including their quotients modulo $2^L$. On blocks of bounded total
span in units of $\log N$ each quotient has boundedly many choices.
The [prime tuple sieve](GapPacketSieve.lean) then rules out too few
codes. This does not yet supply the required constant.

## Fixed signature words

Keep the short-test depth and period $U_N$ above. For stride $d$ and
$k=h+1$ letters, count starts $N≤i<2N-dh$ by phase $r=i\bmod U_N$
and word $w=(s_i,s_{i+d},…,s_{i+dh})$. Include self-pairs in
$$
M_d(c,h,N)=\frac{(c\log N)^{h+1}U_N}{N^2}\sum_{r,w}n_{r,w}^2.
$$
The [open input](GapRankStrideTargets.lean) asks for **some** $c>e/2$
and **arbitrarily large fixed** $h$, each with **arbitrarily late**
$N$ satisfying $M_2(c,h,N)≤1$.

For total word rank at most $A$, adding a slack coordinate gives
[at most](GapRankWord.lean) $U_N\binom{A+k}{k}$ phase-tagged words.
Each start contributes to at most $k$ word costs. Choose
$A=⌊k(\log N/2-1)⌋$. The binomial is at most $(e\log N/2)^k$,
so Cauchy–Schwarz [bounds](GapRankMoment.lean) the fraction with rank
sum at most $A$ by $(e/(2c))^{k/2}$ under the moment hypothesis.
The boundary costs $2h/N$. This gives the rank criterion.

**Why skip every other start?** At stride one, for any fixed $c>0$,
a [fixed wheel](GapRankWheel.lean) of modulus $P$ bounds possible
offset sets of span $H$ by $\binom{φ(P)(⌊H/P⌋+1)}h$ given the initial
prime residue. Here $φ(P)$ counts invertible residue classes.
For suitable $P$ and $H$ proportional to $h\log N$, the
[uniform bound](GapRankWheelLimit.lean) covers at least half the
starts on at most $C\log N(c\log N/4)^h$ words, for all large $N$
and $1≤h≤N/4$. The leading $\log N$ pays for the initial letter.
Hence [for every $c,B>0$](GapRankFixed.lean), $M_1(c,h,N)>B$
for all sufficiently large fixed $h$ and then all sufficiently late $N$.
The separate bound with $\log N≤2^h$ would not imply this order.

At stride two the additive contribution to the new residue is
$2g+g'$ modulo $D=2^L$. For any fixed positive $P$, even $D>4P$,
current $p$ coprime to $2P$, and any even $0≤q<D$, the
[local construction](GapRankLocal.lean) gives positive even gaps
with $2g+g'=q+D$, $g≤2P$, $g+g'<2D$ and both new entries coprime
to $2P$. It does not give primes or frequencies.

Run `python3 -I -B research/check-gap-rank-words.py`. At $N=65536$,
$U_N=2$, $L=6$, $c=7/5$, $h=2$, the tagged moments are $1.016735…$
at stride one and $0.298686…$ at stride two. The latter includes
$0.114220…$ from self-pairs, versus a total of $156.835513…$
on the rational control. At $h=3$ the self-pairs alone contribute
$1.773389…$ at stride two. These are downward-truncated finite checks.

### The empirical two-gap test

Write $x=\log N$, $D=2^L$ and $s_i=$ the preceding $L$-gap
signature. The [raw test](GapRawStrideTargets.lean) uses words
$(s_i,s_{i+2},…,s_{i+2h})$ on a common retained set of starts
$I⊆[N,2N−2h)$. For every $ε>0$ and every $0<c<e/2$ it suffices
to find arbitrarily large fixed $h$, each with arbitrarily late $N$,
some $2L≤N$ and $|I|≥(1−ε)N$ such that
$(cx)^{h+1}∑_w n_w²≤N²$. This [absorbs](GapRawStride.lean) any
fixed period arising under rationality.

For position $j=0,…,h$ split $I$ by the first $j$ letters. At
$j=0$ subdivide by $s_{i-2}$, weighting subdivisions by visits.
In each resulting group let $p$ be the empirical distribution of
$n=2g_{i+2j-2}+g_{i+2j-1}$. With $r=1−2/x$, the
[reference probability](GapWheelBudget.lean) for independent
positive even geometric gaps of mean $x$ is
$q(6+4u+2b)=(1−r)r^b(r^u−r^{2u+1})$, $b=0,1$.
Average $∑_n p(n)^2/q(n)$ across prefixes with weights proportional
to squared prefix counts. The [open input](GapInnovationTargets.lean)
asks for at most $5/4$ at **each** step on one common $I$, with the
same order in $ε,h,N$, $2≤L≤N/2$ and $r^{D/4}≤1/16$.
For $x≥200$, [folding](GapFoldResidue.lean) $q$ modulo $D$
costs at most $0.58/x$ per residue. Since the next label is
$4s_{i+2j-2}+n$ modulo $D$, the [collision factor](GapInnovation.lean)
is at most $0.725/x$ per step, below $2/(ex)$.

**Finite wheel benchmark.** Let $W$ be any fixed product of distinct
odd primes. At a wheel prime $ℓ$ suppose the next two residues are
fresh independent uniform nonzero classes $B,C$. Given current
residue $A$, $n≡B+C−2A$. Of the $(ℓ−1)^2$ pairs, $ℓ−1$ give
$−2A$ and $ℓ−2$ give each other class. This independence is a
model assumption. Across wheel primes the product law has
[normalized squared mass](GapWheelTilt.lean)
$∏_{ℓ∣W}(1+1/(ℓ−1)^3)≤6/5$. The bound survives
[any posterior mixture](GapWheelPosterior.lean) of the exceptional
classes after observing a history.

Truncate $q$ to $u=kW+j$ with $0≤k<K$, $0≤j<W$ and normalize.
Keep $k,b$ and replace $u$ by $(k+2)W+a$, choosing $a$ by this
mixture. Indeed $6+4a+2b$ is invertible as a function of $a$
modulo every wheel prime. The new $n'$ exceeds $n$ by between
$4W$ and $12W$. The [lift](GapWheelPosteriorTargets.lean) changes
the first gap by less than $2W$, realizes both requested future
residues, and keeps both gaps positive and even. For $x≥300W$
and all sufficiently large finite $K$, the resulting
[probability law](GapWheelBudget.lean) has cost at most $5/4$.
This checks local compatibility for one conditional transition.
It gives no empirical bound for primes or for overlapping starts.

Run `python3 -I -B research/check-gap-innovation.py`. At
$N=262144$, $L=7$, $h=2$, keeping starts with all three innovations
at most $12x$ leaves $256800$ of $262140$ starts. The three costs
rounded down to six decimals are $1.296892$, $1.297386$, $2.171364$.
The rational control gives $74.302558$, $37.650516$, $36.658877$.
Neither passes the budget. Here $x<200$.

A possible sharpening on paper is to let $D/x$ grow. Completing
the square in [the folded tail](GapFoldPeak.lean) bounds $x$ times
its mass by $(1+a)/(2r(1-a))$ with $a=r^{D/4}$. This approaches
$1/2$, suggesting any fixed cost below $4/e$ might suffice in
that regime. The larger modulus also refines the history groups,
so an empirical estimate would need to hold at the new depth.

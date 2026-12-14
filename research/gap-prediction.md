# Predicting a future gap from preceding residues

Authors: Eric Vergo, OpenAI Codex.

Use [the all-prime conventions](gap-mean.md#short-gap-test), $p_0=2$,
$g_i=p_{i+1}-p_i$, $S=∑p_i/2^{i+1}$, $D=2^L$ and
$A_{i,L}=∑_{j<L}2^{L-1-j}g_{i+j}$. Write $T_i=∑_{j≥0}p_{i+j}/2^{j+1}$
and $G_i=T_i-p_i$. In the shell $N≤i<2N$ group the starts into classes
$C$ by **unmultiplied** signature $s_i=A_{i,L}\bmod D$. The first
unseen gap is $g_{i+L}$. The budget
$$
 U=∑_iG_{i+L}=T_{2N+L}-T_{N+L}∼N\log N
$$
uses the [prime number theorem](GapMeanScale.lean) when $L=o(N)$.
Finite certificates can replace $U$ by any certified upper bound.
The required excess on arbitrarily large shells is **open**.

## One future gap

Set $v_i=g_{i+L}/2$. For each positive cutoff $B$ compute
$$
 H_B=∑_C\min_{t≥0}\left(|C|t+\frac D B\#\{i∈C:v_i>t\}\right).
$$
There is a separate price $t$ for each class. It suffices to try
zero and the observed values, since the cost increases between them
and jumps down at ties. Each summand at $t$ is nondecreasing as the
cutoff decreases. There is no cap on the gaps.

**Finite implication.** If $H_B>U$, the reduced denominator of $S$,
if rational, is greater than $B$. The [Lean statement](GapThresholdTargets.lean)
tests all price functions, which is equivalent by separate minimization.
Consequently it suffices to prove, for some fixed $δ>0$, that for
arbitrarily large $N$ with $L=o(N)$ and $B→∞$,
$$
 H_B>(1+δ)N\log N.
$$
This last test needs only gaps through index $2N+L-1$. The finite
comparison with $U$ also needs certified tail estimates at two endpoints.

**Proof.** For a proposed denominator $b$ define
$R_i=D-((b A_{i,L})\bmod D)$, so $R_i=D$ at zero residue.
If $bS$ is integral then $b G_{i+L}$ is positive, integral and congruent
to $R_i$ modulo $D$. Choose $t=R_i/b$, constant on the class.
As $G_{i+L}>v_i$, each $v_i≥t$ costs at least one additional $D/b$,
which is at least $D/B$ for $b≤B$. The test charges just strict excesses.
Summing proves the [claim](GapThreshold.lean).

A prescribed $b$ permits the [stronger residue test](gap-mean.md#short-gap-test).
For $k≥1$ write $P_i=A_{i+L,k}/2^k$ and
$R'_i=2^{L+k}-((b A_{i,L+k})\bmod 2^{L+k})$. Even without rationality,
$$
 E_i=\frac{R'_i+bA_{i+L,k}}{2^kb}
 =\frac{R_i}b+\frac D b
 \left(1+\left\lfloor\frac{bP_i-R_i}{D}\right\rfloor\right).
$$
Indeed $E_i$ is the least member of the lattice $R_i/b+(D/b)ℤ$
strictly above $P_i$. Equality $bP_i=R_i$ costs a whole wrap.
For $k=1$, $H_B≤∑ E_i$ for **every** $1≤b≤B$, by choosing that
$b$'s prices. Comparing $∑ E_i$ with $U$ is exactly the mean residue
test at $L+k$ by $2^k G_{i+L}=A_{i+L,k}+G_{i+L+k}$.
The advantage is the simultaneous quantifier. One calculation loses
the specific phases but tests every small denominator at once.

For $d=D/B>\max_i v_i$ the class minimum is the exact infimum of the
cost of placing the $G$'s strictly above the observations on a common
lattice of step $d$ with unknown real phase. At phase $0<t≤d$ the
cost is $|C|t+d\#\{v_i≥t\}$. Take right limits at the candidates,
including zero. For general $d$ the test only charges one wrap.

## Where prime information is missing

A sufficient special case uses fixed $A>2$, and $h_C$ visits in class
$C$ with $g_{i+L}>A\log N$. Write $a=A\log N/2$. Each class costs
at least $\min(|C|a,(D/B)h_C)$, by splitting at $t=a$. Thus it suffices
for some $η>0$ to prove
$$
 \sum_C\min(|C|,K h_C)>(2/A+η)N,
 \qquad K≤D/(Ba).
$$
The required spread is by **visits**, allowing repeated use of each
long gap at most $K$ times. $K$ can grow. Under rationality, if
$D/\log N→∞$, all but $o(N)$ long gaps lie in classes with
$R_i/b>a$, together occupying at most $(2/A+o(1))N$ visits.
This follows by charging $D/b$ to each exception. The relevant
concentration is in arbitrary unions of classes, including small
classes with high long-gap rates. Counting only the largest classes
by size could miss the concentration entirely.

[OpenAI, *Positive lower density of large prime gaps*, Theorem 1.1 and
p. 4](https://github.com/openai/math/blob/main/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf)
gives positive lower density for each fixed factor, without a numerical
proportion for this test. The proof gives $\gg_A X/\log X$ starts
in $(X,2X+O_A(\log X)]$ for a suitably larger fixed factor.
Taking $X=p_N$, PNT discards only $o(N)$ indices outside our shifted
shell. The [external Lean statement](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/PrimeGaps/Main.lean)
was read separately, without local kernel replay.
This gives many long gaps unconditionally. The argument controls
prime counts in the forward interval, with no estimate here for the
distribution across a growing number of **preceding** signatures.
A lower bound on $∑ h_C$ alone allows every hit to be in classes of
small total mass. It does not resolve the displayed condition.
A direct proof for $H_B$ could instead combine moderate gaps at many
thresholds.

## Capped forecasts and median loss

Assign every visit $i$ to a visit $f(i)$ in its class, with at most
$K≥1$ visits assigned to each target. Put $F=∑_i\min(c,P_{f(i)})$
for a fixed cap $c≥0$ within the shell. The best assignment in a
class of size $s$ takes $K$ copies of each of the largest $⌊s/K⌋$
values, then $s\bmod K$ copies of the next, omitting the last term
if the remainder vanishes.

* [Direct bound](GapForecast.lean) under rationality:
  $F≤(1+Kcb/D)U$. Whenever $G_{f(i)+L}>G_{i+L}$ the leader's
  tail is at least $D/b$, by the lattice difference. Such a target
  contributes at most $Kc$ in total. This proves irrationality from
  $F>(1+δ)N\log N$ infinitely often at any fixed $k$, $L=o(N)$,
  $Kc/D→0$.
* [Exact charge](GapForecastWrap.lean) when $Kbc≤D$:
  $F≤∑ E_i$ even without rationality, so $F≤U$ under rationality.
  For any class price $t$, assignments to leaders with $P_j≤t$ cost
  at most $t$ each. Each excess leader costs at most $Kc$ for all
  its assignments. At $k=1$, $Kc≤D/B$ therefore gives $F≤H_B$.
  The uncapped test dominates all these assignments simultaneously.

For capped values $y_i=\min(c,P_i)$ the optimum per class is
$\min_t(st+K∑(y_i-t)_+)$ by choosing the cutoff at the last selected
value. At $K=2$ this is $∑ y_i$ plus the minimum total absolute error
about a median. The maximum permutation sum of absolute differences
is twice that error, attained by reversing sorted order, by the
triangle inequality about a median. Uniform independent pairing
within a class cannot improve this maximum.

For fixed $k$ and $c/D→0$, rationality forces the total median error
at most $(2^{-k}+o(1))N\log N$. Indeed use class predictor
$\min(c,R_i/b)$. On visits with $bG_{i+L}≤D$ its error is at most
$2^{-k}G_{i+L+k}$, and all other visits together cost at most $cbU/D$.
For $k=1$ this median threshold alone is automatic by predicting zero
and summing the half-gaps. Larger capacities escape that limitation.

## Two matching packets

Take two starts $n,m$ with $s_n=s_m$. If $bS$ is integral,
$b(G_{m+L}-G_{n+L})=Dz$ for some integer $z$, with this sign order.
No bound on the other gaps in the shell is required.
At $t=i+L$ form the interval
$$
 2^J G_t∈(a_i,u_i],\quad a_i=A_{t,J},\quad
 u_i=a_i+16((t+J+5)^2+2).
$$
This uses positivity and the [quadratic tail bound](GapTailWitness.lean).
The [finite pair test](GapPair.lean) is
$$
 u_n≤a_m,\qquad B(u_m-a_n)≤2^{L+J}.
$$
Both equalities are allowed. The first forces $z>0$, the second
forces $z<1$ if $b≤B$, since the lower endpoints are open.

[Hand check](GapPairFixture.lean) at $n=11,m=13,L=4,J=17$.
The initial packets start at 37 and 43, and have numerators 54 and
70, both 6 modulo 16. The forward packets start at 53 and 61 and
end at 137 and 149. The intervals are $(620422,642358]$ and
$(646694,671062]$. The outer width is 50640, with
$41·50640≤2^{21}<42·50640$. This witnesses the exclusion through 41.

Allowing arbitrarily large future depth makes the unbounded pair
test equivalent to irrationality. Indeed, if $S$ is irrational,
[distinct indices give distinct fractional parts](../RokickiConstant/General/ErdosTailOrbit.lean).
For any $D=o(N)$, including powers of two near $N^α$ with $0<α<1$,
a positive fraction of terminals have $G≤2\log N$ by the budget.
Some class contains $\gg N/D$ of them. Consecutive values in sorted
order give a positive separation $O(D\log N/N)$ for at least one
pair. For each $B$ this is eventually less than $D/B$, and taking
$J$ sufficiently large certifies both strict comparisons. There is
no lower separation estimate here. Even $J≈2\log_2 N$ gives only
bounded enclosure widths by the displayed quadratic estimate.
Hence a pair with genuinely short certified future remains a separate
challenge. The one-gap test instead uses the aggregate budget.

## Checks

Run `python3 -I -B research/check-gap-prediction.py`. Exact comparisons
use integers, outward-rounded endpoints at $2^{-96}$ for $U$, and
independent rational checks at each capacity cutoff and its successor.
The CLI checks touching endpoints and both signs on synthetic intervals,
the hand example, integer minimization against exhaustive half-unit
price searches, small permutation optima and two rational controls.
For shell mean $m=(p_{2N+L}-p_{N+L})/N$ it uses $c=2m$. The uncapped
test uses only the first future gap. Zero means inconclusive.

| $N$ | $L$ | Uncapped cutoff | Exact charge, $K=8$ | $F/(Nm)$, $K=8$ |
|---:|---:|---:|---:|---:|
|4096|8|13|1|1.22145|
|4096|10|33|5|1.10667|
|65536|8|12|1|1.31522|
|65536|10|47|4|1.30688|
|262144|10|44|4|1.32367|
|262144|12|173|16|1.31683|

At the last row discarding gaps above $4m$ by giving them zero
score still gives $1.24773$. The median and uniform pair errors as
ratios to $2^{-k}Nm$ and $2^{1-k}Nm$ are $1.31780$ and $0.93213$
at $k=2$. The printed hot count, 243099 visits, uses $g≥3m$
at least once per hundred visits within the class.
The pair scan checks only neighbors in order of lower endpoints.
At $J=46$ it finds starts 267527 and 262870 excluding through
127444. At $J=80$ starts 498282 and 370815 exclude through
29006641047. These small finite certificates test possible
asymptotic methods. The [101-prime certificate](PrimeSeriesCertificate.lean)
already gives the stronger lower bound 4817608739903.

The alternating gaps $2,4$ from 2 give $S=14/3$ and zero median
loss in the test. The second control has rational value 4. Since
$7/2<S<4$, keep $x_0=2$ and divide the digits of $4-S$ starting
at the second digit into chunks. At index $i≥1$ choose the longest
$t≤\max(1,⌊\log_2\log_2 i⌋)$ with $g_{i+t-1}≥2^t$, using 1 at
$i=1$. Length one always works. Add the integer encoded by the
chunk to the last entry only. This preserves strict increase and
the total correction by the binary weights. For any fixed length
$r$, the fraction of starts forced below $r$ is eventually bounded
by the fraction with $g_{i+r-1}<2^r$, which tends to zero by
[fixed-gap sparsity](PrimeGapDensity.lean). Longer chunks cost
at most one edit per $r$ entries. Thus the edit density tends to
zero. At $N=262144$ there are still 71764 edits in the unshifted shell.
This simpler control has no prescribed congruences. The script
certifies each bit from the fractional suffix of $-T_i$, checks
the recurrence from $T_0(x)=4$, and uses $x_i≤2p_i$ for the
quadratic enclosure. All six control shells give cutoff zero.
The [stronger model](gap-sparse-model.md) preserves congruences and
bounded gap patterns as well.

Run `bash research/check-gap-prediction.sh` on the prepared Lean 4.36
checkout for the CLI, 21 modules, stock kernel replay and ten axiom
checks. The [finite lattice](GapPairTargets.lean),
[capacity](GapForecastTargets.lean), [exact charge](GapForecastWrapTargets.lean)
and [uncapped](GapThresholdTargets.lean) claims have author Lean proofs.
The hand example is kernel-reduced. The shell table is a separate
computation. The converse with unrestricted $J$, sorting arguments,
interpretations and research targets above are on paper.

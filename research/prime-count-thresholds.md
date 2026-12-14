# Prime counts at bit thresholds

Write the primes as \(p_1=2,p_2=3,\ldots\), set \(S=\sum_{n\ge1}p_n/2^n\), and let \(S_k\) retain the initial prime 2 and replace each odd prime by its least nonnegative residue modulo \(M=2^k\). For \(k\ge1\) put \(a_j=\pi(jM)\), counting all primes up to and including \(jM\). With \(\rho_k\) the binary reading of bit \(k\) of the odd primes in order, starting at \(3\) with weight \(1/2\), the two exact identities are

\[
 S-S_k=M\sum_{j\ge1}2^{-a_j},\qquad
 \rho_k=2\sum_{j\ge1}(-1)^{j+1}2^{-a_j}.
\]

The omitted contribution of an odd prime counts the multiples of \(M\) below that prime. For the threshold \(jM\), the contributing prime weights start with \(2^{-(a_j+1)}\) and sum to \(2^{-a_j}\). The prime 2 needs separate care at \(k=1\). The project defines its contribution to every section to be exactly 1, independently of the odd-prime residues. Thus it contributes no omitted mass. Subtract the formulas for two consecutive sections to obtain the alternating identity. The positive series is summable, so the alternating one converges absolutely.

For a finite check take \(k=2\) and retain the primes through 13. The thresholds 4, 8 and 12 have prime counts 2, 4 and 5. Their finite column masses are \(15/64,3/64,1/64\). The omitted sum is \(4(15+3+1)/64=19/16\). The second bit of the odd primes 3, 5, 7, 11, 13 gives 0, 1, 1, 0, 1, whose binary prefix is \(13/32=2(15-3+1)/64\).

The declarations are `positiveThresholdIdentity` and `alternatingThresholdIdentity` in `research/PrimeCountThresholds.lean`. The prepared external check includes both modules via `bash research/external/check-shiu.sh`. For each fixed positive integer \(h\), both remaining sums, starting at \(j=h\) and orienting the alternating sum with positive first term, are asymptotic to \(2^{-a_h}\) as \(k\) tends to infinity. The declarations are `positiveThresholdRemainders` and `alternatingThresholdRemainders` in `research/PrimeThresholdRemainders.lean`.

To bound the error, write \(f(j)=2^{-a_j}\) and \(T(h)=\sum_{j\ge h}f(j)\). The prime number theorem gives at least two primes between \(x\) and \(2x\) for every sufficiently large \(x\), so \(f(2j)\le f(j)/4\) uniformly in \(j\ge1\) for large \(k\). Pairing even and odd indices gives \(T(2h)\le T(h)/2\), whereas the first \(h\) terms sum to at most \(hf(h)\). Thus \(T(h)\le2hf(h)\). The prime number theorem also gives \(a_{h+1}-a_h\to\infty\), so \(T(h+1)/f(h)\to0\). The same bound controls the absolute error of the alternating sum. In particular the second correction for \(S-S_k\) is asymptotic to \(M2^{-\pi(2M)}\), and that for \(\rho_k\) to \(-2\cdot2^{-\pi(2M)}\).

## Powers in the numerator

For positive exponent \(t\), the section keeps \(2^t/2\) and retains \(k\) bits of each subsequent numerator \(p^t\). For odd \(t\) it is irrational exactly for \(k\ge2\), and the two-bit section is \(2^t/2+1/2+\rho\). For even \(t=2^v u\) with \(u\) odd and \(v\ge1\), it is irrational exactly for \(k\ge v+3\). At that first depth the residues are \(1\) and \(1+2^{v+2}\), with the second value occurring for primes 3 or 5 modulo eight. If \(C\) reads the indicator of those two classes in binary over the odd primes, the section equals \(2^t/2+1/2+2^{v+1}C\).

For instance, squaring the odd classes 1, 3, 5, 7 gives 1, 9, 9, 1 modulo 16. Raising to the fourth power gives 1, 17, 17, 1 modulo 32. Each successive squaring shifts the first variable bit up one place. Raising to an odd power preserves this bit. The formal arguments take residues on all odd inputs. The weights at 1 and 3 differ at the threshold and therefore differ at every higher depth. Shiu's classification gives irrationality for those finite sections. The full prime-power series still has open arithmetic status.

The exact first-section formulas are `powerSection_two_of_odd` and `powerSection_even_threshold` in `research/PrimePowerSections.lean`. The closed prime theorem is `RokickiConstant.External.powerSectionIrrationality` in `research/external/PrimePowerSections.lean`.

## Reading the prime-exponent function at the boundary

For \(H(z)=\sum_{n\ge1} z^{p_n}/2^n\), the imaginary-unit value is \(H(i)=-1/2+i(1/2-\rho)\). The first prime contributes \(-1/2\). Every odd prime in class 1 modulo 4 contributes a positive imaginary term, and every prime in class 3 contributes a negative one.

Along real radii \(r\uparrow1\), the quotient \((H(1)-H(r))/(1-r)\) tends to \(S\). Each term is a geometric sum with \(p_n\) terms divided by \(2^n\). On \(0\le r<1\) it is bounded by \(p_n/2^n\), and these bounds sum to \(S\). Dominated convergence gives the radial derivative. Through the first five primes 2, 3, 5, 7, 11, the two finite quantities at the boundary are \(-1/2-7i/32\) and \(101/32\). The exact infinite statements are `primeExponentAtI` and `primeExponentRadialDerivative` in `research/PrimeExponentFunction.lean`.

## Binary positions in the omitted value

Put $V_k=(S-S_k)/2^k$. For each fixed $h\ge1$ and all sufficiently large
$k$, the first $h$ one positions in the ordinary binary expansion of $V_k$
are exactly $a_1,\ldots,a_h$. Here position 1 has weight $1/2$. After
truncation at position $a_h$, the integer prefix is
$\sum_{j=1}^h2^{a_h-a_j}$. The input excluding carries is that the complete
threshold remainder starting at $h$ lies between $2^{-a_h}$ and
$2\cdot2^{-a_h}$, with strict upper endpoint; this follows from the
relative remainder theorem. The PNT makes these finitely many prime counts
eventually strictly increasing. The argument concerns the normalized
difference from the exact section; $S$ alone does not supply $S_k$.
[Prefix theorem](ThresholdDecoding.lean).

An effective alternative computes a quotient numerator $Q$ over the
first $N+1$ primes, retaining the initial 2 intact. Each later prime $p$
updates the numerator to $2Q+\lfloor p/2^k\rfloor$. Then $V_k$ lies
between $Q/2^{N+1}$ and that number plus
$16((N+4)^2+2(N+4)+3)/2^{N+1+k}$. For $k=3$, the 22 primes below 80
give $Q=339147$. Consequently $512 V_3$ lies in
$[339147/8192,340503/8192]$, strictly between 41 and 42. The nine-bit prefix
is 000101001, with its ones at positions 4, 6 and 9, exactly
$\pi(8),\pi(16),\pi(24)$. [Certified interval and example](ThresholdPrefixCertificate.lean).

At the same depth $k=3$, the multipliers 25 and 26 give
$\pi(200)=\pi(208)=46$. Their two contributions of weight $2^{-46}$
carry into the preceding position. The 62 primes below 300 certify
$\lfloor 2^{46} V_3\rfloor=5690123605722$. Its even parity shows that
the actual 46th bit is zero. [Collision certificate](ThresholdPrefixCertificate.lean).

On the prepared 4.33 pin, one constant $d>0$ works for all sufficiently
large $k$ and all $h\le\exp(d\sqrt{k})$ simultaneously, decoding through
multiplier $h+1$. The prime-count remainder in the Siegel–Walfisz estimate
gives at least $k+4$ primes in each required interval of length $2^k$.
The uniform bound on the threshold sum beyond a multiplier $m$ is
$2m\,2^{-\pi(m2^k)}$. These two estimates prevent a carry from any later
threshold into the indicated prefix. [Uniform tail and carry criterion](UniformThresholdDecoding.lean) ·
[Prime-bin proof](external/ThresholdPrimeBins.lean) ·
[Closed growing-prefix theorem](external/GrowingThresholdDecoding.lean).

At $k=3$ exactly 24 initial markers agree. The last matched count is
$\pi(192)=43$. The 25th one is at position 45, while the 25th predicted
marker is $\pi(200)=46$. The finite certificate compares the set bits
of the actual 46-bit integer prefix against the entire list of initial
prime counts. It also checks strict increase through multiplier 25.
[Maximal prefix certificate](ThresholdPrefixCertificate.lean).

For power-length prefixes, it suffices that every sufficiently late interval
$[x-Cx^\theta,x]$ contain a prime. Dividing each required bin of width
$M=2^k$ into $k+4$ disjoint parts leaves room for a full such interval in
each part whenever $h\le M^\alpha$ and $(1+\alpha)\theta<1$. The same
no-carry bound then applies. In particular the published Baker–Harman–Pintz
theorem with $\theta=21/40$ yields every $0\le\alpha<19/21$ on paper.
The prime-window premise remains explicit in Lean. The weaker window
exponents strictly above $7/12$ already yield every $\alpha<5/7$.
[Power-scale transfer](PowerThresholdDecoding.lean) ·
[Baker, Harman and Pintz, Theorem 1](https://doi.org/10.1112/plms/83.3.532).

For a local kernel replay on the prepared 4.33 pin, run
`bash research/check-stammer-discrepancy.sh` after
`bash research/external/check-shiu.sh`.

At every fixed depth $k$, let $T_k$ count the consecutive initial markers
decoded exactly, so all prefixes with zero-based endpoint $j<T_k$ pass
and the prefix ending at $T_k$ fails. Write $M=2^k$ and let $P$ be the
product of all primes at most $2M$. Every integer $PM+t$ with $M<t\le 2M$
has a prime factor of $t$ dividing $P$. This factor is strictly smaller
than $PM+t$, so the aligned bin $((P+1)M,(P+2)M]$ contains no prime.
The two predicted marker positions coincide. Thus $T_k\le P+1\le
4^{2M}+1$ for every $k$. A carry can cause earlier failure, as the
$k=3$ fixture shows. The closed 4.33 lower bound gives one $d>0$ with
$\exp(d\sqrt{k})<T_k$ for all sufficiently large $k$.
[Finite horizon](ThresholdHorizon.lean) · [Growing lower bound](external/ThresholdHorizon.lean).

The closed hand check $T_3=24$ applies the general definition directly.
Dividing the 46-bit integer prefix by powers of two gives the exact
floor at each of the 25 predicted positions. The first 24 pass, and
the 25th fails. [Exact horizon at depth three](ThresholdHorizonEight.lean).

## Square-log horizon from an RH interval count

Let $M=2^k$, $b_k=\lfloor M/(100(\log M)^2)\rfloor$ with natural
logarithm, and let $T_k$ be the first zero-based marker index at which
decoding fails. On Lean 4.36 the following single input suffices. For every
sufficiently large integer $x$,
$$\pi(\lfloor x+3\sqrt{x}\log x\rfloor)-\pi(x)>\sqrt{x}.$$
Then for all sufficiently large $k$, every prefix through $h\le b_k$
decodes exactly and $T_k>b_k$.
[Precise target](RHThresholdTargets.lean) · [Proof](RHThreshold.lean)

On RH, Theorem 3, equation (1.13), with $\alpha=1$ gives an infimum
of admissible interval constants below $63/25$. Monotonicity in interval
length therefore makes 3 admissible, with normalized lower limit strictly
above one. The Lean wrapper also accepts the literal real lower limit above one at any
constant $c\le3$ and proves the restriction to integer left endpoints,
monotonicity in the length and the final horizon. The analytic lower-limit
estimate itself remains external. The one-prime
gap estimate in Corollary 4 governs a different statistic.
[Carneiro, Milinovich and Soundararajan, p. 5](https://arxiv.org/pdf/1708.04122#page=5)

For $x=(j+1)M$ and $j\le b_k$, the width $3\sqrt{x}\log x$ is at most
$(0.6+o(1))M$ uniformly. The formal proof uses the weaker sufficient bound
of $M$. Each bin $((j+1)M,(j+2)M]$ then has at least $k+4$ primes,
including the bin following the final decoded marker. This controls the
carry from later markers. At $k=16$, $M=65{,}536$ and $b_k=5$. The six
successive bin counts are 5709, 5453, 5296, 5223, 5112 and 5033.
This finite count illustrates the bin convention. The formal theorem
provides an eventual bound without an explicit first depth.
[Carry criterion](UniformThresholdDecoding.lean)

From a checkout with the default core targets built, run
`bash research/check-rh-threshold.sh` to compile the research modules
in isolation, replay the headline and print its axioms.

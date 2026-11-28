# A decreasing sequence from the original prime digits

Let dₙ be one when the nth odd prime is 3 modulo 4, counting from n=0 at 3. Write F(z)=Σ dₙzⁿ⁺¹ and ρ=F(1/2). For b≥4 define

D(b) = 2(b−1)/(b−2) · (ρ−(b/2)F(1/b)).

For every integer b≥4, D(2b)<D(b). At b=2ᵏ for k≥2, each D(b) is irrational, lies below one half, and converges to 2ρ−1 as k tends to infinity. These facts about real series are unconditional. An interpretation as a conditional density of first power failures also needs a splitting law on the eligible prime population. [Quartic population and hypothesis](quartic-nonresidues.md)

For a hand check, put E=2ρ−1 and U=bF(1/b)−1. The first two digits, at 3 and 5, are 1 and 0, so 0≤(b−1)U≤1/b. Expanding D gives

(E−1/b)/(b−2) ≤ D(b)−E ≤ E/(b−2).

The lower bound at b exceeds the upper bound at 2b if E>2/b−2/b². The latter expression is at most 3/8 for b≥4, since (b−4)(3b−4)≥0. The first four digits 1011 give E≥3/8; the digit at 19 is one, so the inequality is strict. The upper bound tends to zero. Irrationality at dyadic b follows by multiplying the signed-dyadic irrational value ρ−(b/2)F(1/b) by a nonzero rational.

The first 24 odd primes end at 97. Their digit numerators in bases two and four are 11750764 and 75888050902096. The remaining normalized tails lie in [0,1] and [0,1/3]. Thus

68053505983247/140737488355328 ≤ D(4) ≤ 4253345696817/8796093022208 < 1/2.

The finite certificate computes primality and the number of smaller primes at every position in Lean's kernel. [Prime certificate](CrossBaseBias.lean) · [Strict decrease and limit](CrossBaseBiasLimit.lean) · [Closed irrationality theorem](external/CrossBaseBias.lean)

### Reading the normalized truncation errors

Let Eₙ be the error after n digits, multiplied by 2ⁿ, including E₀=ρ. On |z|<1 the geometric average D(z)=(1−z)Σₙ Eₙ₊₁zⁿ is analytic and satisfies

z(1−2z)D(z)=(1−z)(2ρz−F(z)).

Thus D(1/b)=D(b) in the integer-radix notation above for every b≥3. The series itself defines the value at z=1/2. Its constant term is E₁=2ρ−1. At each degree n≥1 the coefficient is Eₙ₊₁−Eₙ=Eₙ−dₙ. Since 0<Eₙ<1, its sign is negative exactly when the odd prime of zero-based rank n is 3 modulo 4. For example, degree one reads prime 5 and has positive sign, while degree two reads prime 7 and has negative sign. The magnitude of every coefficient is less than one. Omitting all degrees from N onward incurs error at most rᴺ/(1−r) on |z|≤r<1. [Curve identity, sign decoder and uniform bound](CrossBaseErrorCurve.lean)

### Reading one value after a finite prime prefix

Fix any integer b≥3 and precision allowance ε>0. There exists a seed length S such that, for every N≥S, a candidate binary stream with the actual S-bit seed and a bias within 2^(−(1+ε)N) of D(b) must share the first N actual bits. In particular, two bias values in the same rational interval of that width satisfy the test. Knowing a dyadic cell with ⌈(1+ε)N⌉ bits of precision suffices. Equality of the full values determines the entire stream once the seed is supplied. The proof supplies existence of S; its numerical size remains unknown. The first bit always cancels between the binary and sparse readings, so even the true stream has a second representation when that bit can change. [Precision and exact seed recovery](CrossBaseBiasPrimeDecoding.lean) · [Rational measurement intervals](CrossBaseBiasDecoding.lean)

To check the separation, call the first differing zero-based index m. The binary expansions lie on opposite sides of a grid point a/2^(m+1), allowing equality at either endpoint. The two sparse tails still share the preceding m digits and differ by at most b^(−m). Hence the binary distance from ρ to that grid point is at most the bias difference plus (b/2)b^(−m). The established dyadic approximation bound for ρ makes this impossible at large m under the prescribed precision. For example, after the common prefix 10, the prime 7 has bit one while 100111… reads exactly 5/8. In the other direction, the prime 5 has bit zero and the candidate 11000… reaches the boundary 3/4. [First-difference inequality and first-bit cancellation](CrossBaseBiasSeparation.lean)


The seed can be chosen once for each radix, independently of ε. For this fixed seed the depth from which the precision guarantee holds may depend on ε. The proof gives neither a numerical cutoff nor an algorithm for finding a sufficient seed. For such a seed let p(N) be the fewest integer precision bits for which every binary candidate within absolute distance 2^(−p(N)) of D(b) has the correct first N bits. Then p(N)/N tends to one. The lower bound holds for every finite seed S and every N>S. Flip just the bit of zero-based index N−1. The change has magnitude

2(b−1)/(b−2) · [2^(−N)−(b/2)b^(−N)] ≤ 4·2^(−N).

Thus measurement radius 4·2^(−N) already permits a wrong Nth bit. The upper bound follows because 1/b≤1/3<1/√8, allowing the sparse reading to be separated from the nearest dyadic boundary. This cost measures the precision needed to distinguish the true prefix among *all binary candidates* using the observed bias and the seed. Computing prime residues directly supplies independent arithmetic information. [Minimum integer bit cost](CrossBaseBiasOptimal.lean) · [Exact one-bit change](CrossBaseBiasFlip.lean)

A finite test uses b=4, seed 10, and the interval [12/25,49/100]. The 24-prime certificate puts D(4) in the interval. Any candidate beginning 100 has binary reading at most 5/8 and base-four reading at least 1/4, hence bias at most 3(5/8−2/4)=3/8. The candidate therefore cannot lie in the interval. This recovers the bit at prime 7 and makes no claim about how long a seed suffices for all later bits.

### Additive excess over one bit per digit

For every integer radix b≥3, every finite seed S, and every fixed C≥0, arbitrarily large N admit a wrong N-bit prefix within absolute distance 2^(−N−C) of the true bias. For the fixed seed giving p(N)/N→1, this says p(N)>N+C arbitrarily late for every C. Thus the excess is unbounded even though it is sublinear.

Take a digit one at zero-based index m followed by L zeros and put N=m+1. Keep the digits below m, flip the one to zero, and continue with ones forever. This is the other binary representation of the dyadic boundary. Its binary distance from ρ is at most 2^(−N−L). The sparse readings agree through their first m digits, giving the following bound for the bias difference:

4 · [2^(−N−L)+(b/2)b^(−m)].

Taking L=C+3 and then m sufficiently large makes this at most 2^(−N−C). The prime density input yields the first-order limit via dyadic approximation. For the unbounded excess, Shiu’s prime-run conclusion supplies arbitrarily long zero runs, while infinitely many ones allow their preceding boundary to be taken arbitrarily late. The argument needs no quantitative frequency of long runs. [Run and endpoint argument](CrossBaseBiasLongRuns.lean) · [Closed original-prime statements](external/CrossBaseBiasExcess.lean)

At b=4 the odd prime of index 74 is 383, followed by 389, 397, 401 and 409. Their bits are 10000, so N=75 and L=4. The boundary candidate shares the 74-bit seed, has the wrong 75th bit, and lies within 4(2⁻⁷⁹+2·4⁻⁷⁴)<2⁻⁷⁶ of the actual bias. Even 76 bits of absolute precision fail this 75-bit test.

### Which prime run determines the bit cost?

Let R(N) be the least index j≥N with d(j)≠d(N). The target prefix consists of d(0),…,d(N−1). Thus the run starts at or before the **first unused digit** d(N) and ends immediately before R(N). Both real prime digit values occur infinitely often.

For each integer b≥3 there is one finite seed for which, eventually at every depth N,

R(N)−3 ≤ p(N) ≤ R(N)+2.

At the same seed p(N)/N→1, p(N)≤N+3 arbitrarily late, and p(N)>N+C arbitrarily late for every fixed C. The small-excess subsequence takes N just before a change, where R(N)=N+1. The upper and lower run-end bounds and the small-excess conclusion use the prime-digit mean through the dyadic approximation bound; the unbounded-excess conclusion additionally uses long prime runs. [Run-end cost](CrossBaseBiasRunEndCost.lean) · [Joint theorem at one seed](external/CrossBaseBiasRunEnd.lean)

For a hand proof, the nearest-dyadic estimate shows that for any sufficiently late first differing index m and any competing stream with binary value X, its bias difference is between |X−ρ| and 6|X−ρ|. Indeed the sparse correction is at most half the binary gap. For m<N, some original digit at j between m+1 and R(N), inclusive, matches the digit at m: one of the two indices N and R(N) has that value. Its binary place forces a gap of at least 2⁻⁽ᴿ⁽ᴺ⁾⁺¹⁾. Conversely, choose m as the last digit before N opposite d(N). Flip it and continue at the opposite dyadic endpoint. This candidate attains a binary gap at most 2⁻ᴿ⁽ᴺ⁾. For sufficiently late N this m lies beyond the seed because both digits have already appeared beyond it. [Uniform bias comparison](CrossBaseBiasComparison.lean) · [Endpoint inequalities](CrossBaseBiasBinaryGap.lean)

At indices 74 through 80 the odd primes are 383, 389, 397, 401, 409, 419 and 421. Their bits are 1000010. Consequently R(74)=75, R(75)=R(77)=79 and R(79)=80. At N=75 the last target digit is the one at 383, while the first unused digit is the zero at 389. At N=79 the long preceding zero run is already complete; the first unused digit begins the short one run. A seed of length 76 would cut through the four zeros and so excludes the candidate obtained by changing index 74. The lower bound applies once a subsequent change puts the relevant predecessor beyond the fixed seed. [Prime indices and fixtures](CrossBaseBiasRunEnds.lean)

A separate exact-rational check encloses the actual bias with the first 200 prime digits. For each possible first mismatch from S through N−1 it computes the least and greatest candidate biases using all subsequent zeros or all subsequent ones. The actual-value interval separates from every candidate interval in these examples, so those attained endpoints certify the least successful precision, including failure one bit below it. Run `python3 -B scripts/bias_cost_fixture.py`. The table is a finite calculation distinct from the Lean proof of the eventual theorem.

| Seed S | Depth N | R(N) | p at b=3 | p at b=4 | p at b=8 |
|---:|---:|---:|---:|---:|---:|
| 20 | 74 | 75 | 74 | 74 | 74 |
| 20 | 75 | 79 | 78 | 78 | 79 |
| 20 | 77 | 79 | 78 | 78 | 79 |
| 20 | 79 | 80 | 79 | 80 | 80 |
| 76 | 77 | 79 | 76 | 76 | 77 |

### The measurement gap and the original prediction error

Fix an integer radix $b\ge3$. Among all binary streams that agree with the
first $S$ prime digits and disagree at some index strictly below $N$, let
$g_{b,S}(N)$ be the infimum of their absolute bias differences from $D_b$.
Constant tails are admissible. For each radix there is one finite seed length
$S$ for which the competing set is eventually nonempty, its gap is positive,
and
\[
 \lim_{N\to\infty}\frac{g_{b,S}(N)}{\operatorname{optimalError}(N)}
 =\frac{2(b-1)}{b-2}.
\]
Here the denominator is the original least-nonresidue prediction error
$2^{-N}\min(E_N,1-E_N)$, with $E_N$ the actual binary tail. The
existence proof supplies no explicit cutoff for $S$.

The infimum for the *binary reading* equals the distance to the nearest
level-$N$ endpoint once both endpoints can be reached after the seed. If
the first unused digit is zero, the lower endpoint is closer. Change the
last one before that run to zero and continue with ones. If the first unused
digit is one, change the last zero before that run to one and continue with
zeros to reach the upper endpoint. Both representations disagree within
the target prefix. Every competing binary reading has a dyadic boundary
between it and the actual reading. For late first differences the sparse
reading contributes a uniformly vanishing fraction of that binary gap.
Earlier differences after the fixed seed stay a positive distance away.

The statements and proofs are in `CrossBaseMeasurementGapTargets.lean`,
`CrossBaseMeasurementEndpoints.lean`, and `CrossBaseMeasurementGap.lean`
(`CrossBase.measurementGapLaw_proof`). Run
`python3 -B scripts/bias_cost_fixture.py` for a finite interval check. At
radix four, seed length 20, and depth 75, the ratio lies strictly between
$3-2^{-60}$ and $3+2^{-60}$. The first unused digit is the zero at prime
389. Flipping the preceding one at prime 383 and continuing with ones
reaches the lower binary endpoint. The fixture encloses the actual reading
using 200 prime digits and checks the extrema at every first mismatch from
20 through 74. This finite instance does not provide a uniform seed cutoff.

### Testing binary normality with folded errors

Write $E_N$ for the binary tail starting at the first unused digit. For
**every** binary stream, the real readings $2\min(E_N,1-E_N)$ are uniformly
distributed on the unit interval exactly when the digits are normal in base
two. Uniformity here counts readings strictly below each interior threshold
$t$ and requires the proportion to approach $t$. The corresponding closed
interval frequencies approach their lengths, including intervals touching
zero or one. Both binary expansions of dyadic endpoints are covered.

In one direction the complement of the folded lower threshold is the closed
central interval $[t/2,1-t/2]$, of length $1-t$. In the other direction, two
windows spelling the same length-$K$ word have binary tails within
$2^{-K}$. Folding multiplies distances by at most two. Around one occurrence
all the others therefore occupy an interval of length at most $4\cdot2^{-K}$.
Uniformity eventually bounds every word frequency by $5\cdot2^{-K}$ for
each fixed $K$. The finite word variance estimate in `GapWordNormality.lean`
then forces the exact normal frequencies at all shorter lengths.
For a hand check, the periodic stream $0101\ldots$ alternates between tails
$1/3$ and $2/3$. Both fold to $2/3$, giving proportion zero below $1/2$.

For each integer $b\ge3$ there exists a fixed seed for which the actual real
readings $((b-2)/(b-1))\,2^N g_{b,S}(N)$ differ from the folded prime tails
by a quantity tending to zero. They are uniformly distributed exactly when
Rokicki's constant is normal in base two. The uniformity criterion uses the
readings themselves without taking fractional parts, so it also handles
finite readings outside the unit interval. Normality of the constant
remains open. The generic theorem is `CrossBase.foldedTailNormalityLaw_proof`
in `FoldedErrorNormality.lean`; the prime results are
`CrossBase.unitUniform_folded_rokicki_iff_isNormal` and
`CrossBase.measurementNormalityLaw_proof` in `MeasurementGapNormality.lean`.

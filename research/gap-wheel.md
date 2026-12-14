# Which prime starts can approach six?

Authors: Eric Vergo, OpenAI Codex.

Write p₀ = 2 and let Gₙ be the average of the gaps starting at pₙ with weights 1/2, 1/4, 1/8, … . If these averages approach six arbitrarily closely from above, the series in Erdős problem 251 is irrational. The search for such prime starts has both positive examples and unconditional exclusions. [Gap criterion](../RokickiConstant/General/ErdosTailOrbit.lean)

## Certified examples

| Starting prime | Strict lower bound on Gₙ−6 | Strict upper bound | Primes in certificate |
|---:|---:|---:|---:|
| 9,199 | 0.005222513238 | 0.005222513239 | 90 |
| 44,491 | 0.000326541707 | 0.000326541708 | 100 |
| 994,559 | 0.000028541846 | 0.000028541847 | 110 |
| 79,244,741 | 0.000016868224 | 0.000016868225 | 120 |
| 196,447,033 | 0.000004888356 | 0.000004888357 | 130 |

Here n is the number of primes strictly below the starting prime. The proof checks primality throughout a short interval beginning at that prime. For every integer x between K and (K+1)², strictly, x is prime exactly when it is coprime to K!. Every composite has a prime divisor at most K. The largest case uses K = 14,017 and the half-open interval [196,447,033, 196,449,503).

Reading the k local primes in order, add each prime to twice the previous numerator, starting at zero. This gives the exact numerator A for the local part of the shifted prime series Tₙ. The remainder in 2ᵏTₙ−A is another shifted prime series, bounded using the existing quadratic prime bound. The identity Gₙ = Tₙ−pₙ then gives both endpoints by integer comparison. The independent census tests primality by trial division and sums gaps directly. Minimality at the published cutoffs is a census result. Lean certifies the five individual infinite tails. At 196,447,033 the independent 192-gap sum further confines the excess to (0.000004888356998, 0.000004888356999). Existence at arbitrarily small positive excess remains open. [Lean certificate](GapTailWitness.lean) · [Independent census](check-gap-tails.py)

## A filter modulo 210

For pₙ > 7 in any of the classes 1, 113, 199 modulo 210, Lean proves Gₙ > 51/8. These classes can therefore be removed when looking for a positive excess below 3/8. The three short lists below are the first allowable offsets of future integers coprime to 210.

| Class | Offsets above the starting prime | Certified lower bound on Gₙ |
|---:|---|---:|
| 1 | 10, 12, 16, 18, 22, 28, 30, 36 | 817/128 |
| 113 | 8, 14, 18, 24, 26 | 103/16 |
| 199 | 10, 12, 22 | 27/4 |

For a hand check, a prime in class 199 cannot have its next three primes earlier than offsets 10, 12 and 22. In the discounted sum of three gaps the coefficients of those three *positions* are 1/4, 1/8 and 1/8. The resulting lower bound is 10/4 + 12/8 + 22/8 = 27/4. This works because moving a future prime to the right increases this expression, even if an individual gap becomes smaller. [Lean proof for all three classes](GapWheelTargets.lean)

## How much does sieving leave unexplained?

For a fixed positive modulus W, visit every integer coprime to W in increasing order, starting at a coprime p. Let f(p) be the discounted average of this walk's successive gaps. It depends only on p modulo W. A full period has h = φ(W) gaps d₀,…,dₕ₋₁, starting at p, and

$$
f(p)=\frac{\sum_{i=0}^{h-1}2^{h-1-i}d_i}{2^h-1}.
$$

If q is the very next coprime integer, 2f(p) = q−p+f(q). Now take p and q to be consecutive primes beyond all prime factors of W. Add the recurrence across the entire intervening walk. This gives

$$
q-p+f(q)-2f(p)=\sum_{p<x<q,\ (x,W)=1}f(x).
$$

In particular the surplus on the left counts only skipped composites, with their weights. Across successive prime gaps this identity telescopes after multiplication by 1/2, 1/4, … . Every step of the coprime walk from a surviving integer has length between 1 and W, since adding W gives another surviving integer. Thus 0 < f ≤ W. The geometrically weighted series of walk values converges, so subtracting its shifted sum cancels all terms except the first. The resulting identity includes convergence of the series on the right:

$$
G_n-f(p_n)=\sum_{j\ge0}2^{-j-1}
  \sum_{p_{n+j}<x<p_{n+j+1},\ (x,W)=1}f(x)>0.
$$

Strictness follows at every starting prime beyond the prime divisors of W. For every index n choose an integer a = 1+tW large enough that a² > pₙ and a > 1. The composite a² is coprime to W and lies strictly between consecutive primes. The sum for this gap includes f(a²) > 0. This also proves that positive terms occur at arbitrarily late indices. Lean verifies the finite interval identity, the convergent infinite identity and strictness. [Lean proofs](GapWheelIdentity.lean)

For a hand check with W = 6, the alternating coprime gaps give f(5 mod 6) = 8/3 and f(1 mod 6) = 10/3. The prime gap from 23 to 29 skips exactly one surviving integer, 25. Both endpoint values are 8/3, so the surplus is 6 + 8/3 − 2(8/3) = 10/3 = f(25). The complete modulus-six evaluation remains a separate Lean target. Proving that the actual prime tails approach six from above at arbitrarily small distance remains open. [Modulus-six target](GapWheelTargets.lean)

## A fixed wheel leaves a uniform positive surplus

Fix W > 0 and any a > 1 coprime to W. Start at a prime p ≥ a larger than all prime factors of W. The next integer x congruent to a modulo aW has p < x ≤ p+aW and x = a(1+tW) for t ≥ 1. It is composite and coprime to W. If it lies in the jth subsequent prime gap, numbered from zero, then j+1 ≤ aW. Its single omitted wheel value is at least one, proving
$$
G_n-f_W(p)\geq 2^{-aW}.
$$
This covers every fixed W by choosing a = W+1. In any phase with f_W(p) ≥ 6 it gives Gₙ ≥ 6+2^(−aW), excluding arbitrarily small approaches above six in that phase. At p = 23 and W = 6, taking a = 5 permits x = 35 in the gap from 31 to 37, although 25 already contributes earlier. The bound applies also when W = 1. [Uniform bound and exclusion](FixedWheelSurplus.lean)

For W dividing V and a start coprime to V, f_W(p) ≤ f_V(p). The finite interval identity gives twice the difference f_W−f_V at the current start at most its value at the next V-survivor. Iterating and using f_W ≤ W rules out a positive difference. For each W every phase has the same reduced rational denominator, a divisor of 2^φ(W)−1. The full-cycle recurrence proves rationality; moving forward from one phase to another multiplies the value by a power of two and subtracts an integer. As a hand check, at 7 the refinement from W = 6 to 30 increases the value from 10/3 to 866/255, a difference of 16/255. The uniform surplus constant depends on W. The varying primorials below give surpluses tending to zero, excluding a common positive lower bound across all wheels and starts. [Monotonicity](GapWheelIdentity.lean) · [Common reduced denominator](WheelDenominator.lean)

## Accuracy when the first gaps agree

Write p = pₙ and take a positive modulus W whose prime divisors are smaller than p. Suppose that for each of the first L prime gaps, the very next coprime integer is the very next prime. Subtracting the two recurrences L times gives the exact residual
$$
G_n-f(p)=2^{-L}(G_{n+L}-f(p_{n+L})).
$$
Lean proves this formula and the strict enclosure $0<G_n-f(p)<2^{-L}G_{n+L}$. The quadratic prime bound gives an explicit upper endpoint $E(n,L)=16((n+L+4)^2+2(n+L+4)+3)/2^L$. [Shared-prefix theorems](GapWheelIdentity.lean) · [Quadratic estimate](GapTailWitness.lean)

There is an elementary uniform approximation as the **starting prime varies**. Take W to be the product of all primes strictly below p, with the empty product equal to one. Every composite between p and p² has a prime divisor strictly below p. Thus the walks agree through any prime endpoint strictly below p². The endpoint condition matters because p² itself survives the sieve. For example, p = 5 gives W = 6 and agrees through 23, but the coprime walk visits 25 next.

On paper an explicit choice is $m=\lfloor p/4\rfloor-5$ for all sufficiently large p. The bound $p_m\le16(m+4)^2<p^2$ makes $L=m-n$ steps available. To bound n, count consecutive blocks of 210 integers. Each contains precisely 48 integers coprime to 210, so $n\le 4+48(\lfloor p/210\rfloor+1)$. Consequently $L\ge (3/140)p-58$ for all sufficiently large p, and $E(n,L)=O(p^2\,2^{-3p/140})$ uniformly over these starting primes. This argument proves uniform decay of the absolute error; the product W and its full period can be very large.

An individual start is certified to satisfy $6<G_n<6+\varepsilon$ if $f(p)\ge6$ and $f(p)+E(n,L)\le6+\varepsilon$. Uniform absolute accuracy does not force any wheel values into those intervals. If positive excesses are smaller than the enclosure error, the lower endpoint may lie below six. The open issue is to establish starts on the required side at arbitrarily small scales. [Erdős criterion](../RokickiConstant/General/ErdosTailOrbit.lean)

### How accurate is the wheel through all primes below p?

Let W be the product of primes below the starting prime p = pₙ, counting p₀ = 2. The first composite surviving the wheel is exactly p². Every smaller composite above p has a prime factor below p; the square is coprime to W. Consequently the number of full shared prime gaps is L = π(p²)−π(p), where π includes the endpoint. The last shared prime is the one immediately below p². At p = 2 it is 3, and L = 1.

Write Δ = Gₙ−f_W(p). The omitted p² adds at least one wheel unit to the skipped weight in the following gap. Its discount is 2⁻⁽ᴸ⁺¹⁾. From the shared-prefix identity and the quadratic prime-tail bound, the enclosure is
$$
2^{-L-1}\leq\Delta < 128p^4\,2^{-L}.
$$
Thus $L-7-4\log_2p\leq-\log_2\Delta\leq L+1$, including both endpoint cases at small primes. By the prime number theorem $L\sim\pi(p^2)\sim p^2/(2\log p)$, and the logarithmic correction is negligible on this scale. Lean checks the finite inequalities and the limit $(-\log_2\Delta)(2\log p)/p^2\to1$ without an external analytic hypothesis. [Finite inequalities](PrimorialWheel.lean) · [Limit using the pinned PNT](PrimorialWheelRate.lean)

The period of the wheel gaps has φ(W) steps, so one common denominator of f_W(p) is D = 2^φ(W)−1. Write d for the reduced denominator. If the Erdős sum were rational with denominator b, every Gₙ would lie on the grid (1/b)ℤ. Strict positivity would then force Δ ≥ 1/(bd). The common denominator alone cannot contradict rationality: φ(W) ≥ 2^(π(p)−2) for p ≥ 3, by multiplying the factors r−1 for primes 3 ≤ r < p. By PNT this grows faster than p², whereas L ≤ p². In particular DΔ grows without bound even using the lower bound on Δ. The unresolved arithmetic quantity is d, which can be smaller than D. For fixed W it is the same at every phase: each successor replaces f by 2f minus an integer, and d divides the odd number D. A subsequence along which d·p⁴/2ᴸ tends to zero would suffice for irrationality by the upper bound. None of these estimates place Gₙ above six at starts arbitrarily close to six. [Orbit formula](../RokickiConstant/General/ErdosTailOrbit.lean)

The small-wheel check enumerates a whole period, compares its exact rational value with a separate forward prime-tail enclosure, and includes the square endpoint.

| p | W | L | Last shared prime | First skipped composite | f_W(p) |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 3 | 4 | 1 |
| 3 | 2 | 2 | 7 | 9 | 2 |
| 5 | 6 | 6 | 23 | 25 | 8/3 |
| 7 | 30 | 11 | 47 | 49 | 866/255 |
| 11 | 210 | 25 | 113 | 121 | 157305295466638/56294995342131 |

At p = 11, the reduced denominator is (2⁴⁸−1)/5. Run `python3 -I -B research/check-gap-tails.py --primorial` to reproduce the table.

## Local verification

From the worktree root run the following commands with the pinned Lean toolchain.

```sh
lake build
out="$PWD/.lake/scratch/gap-certificates"
mkdir -p "$out/research"
lake env lean -o "$out/research/PrimeSeriesCertificate.olean" research/PrimeSeriesCertificate.lean
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean -o "$out/research/GapTailWitness.olean" research/GapTailWitness.lean
lean -o "$out/research/GapWheelTargets.olean" research/GapWheelTargets.lean
lean -o "$out/research/GapWheelIdentity.olean" research/GapWheelIdentity.lean
"$(lean --print-prefix)/bin/leanchecker" -v research.GapTailWitness
"$(lean --print-prefix)/bin/leanchecker" -v research.GapWheelTargets
"$(lean --print-prefix)/bin/leanchecker" -v research.GapWheelIdentity
for module in FixedWheelSurplus WheelDenominator PrimorialWheelTargets PrimorialWheel PrimorialWheelRate; do
  lean -o "$out/research/$module.olean" "research/$module.lean"
  "$(lean --print-prefix)/bin/leanchecker" -v "research.$module"
done
for module in PrimeGapDensity PrimeGapSieveRate PrimeTupleSelberg PrimeTupleLocalCounts \
  PrimeTupleHarmonic PrimeTupleColoring PrimeTupleCollisions PrimeTupleDenominator \
  PrimeTupleKernel PrimeTupleKernelCRT PrimeTupleGoodKernel PrimeTupleSieveAsymptotic \
  PrimeTupleUpperBound PrimeGapBrun PrimeTupleCleanup QuadraticGapPatterns QuadraticGapHeight \
  PrimeTupleEulerRatio PrimeTupleEulerConvergence QuadraticGapDiagonal; do
  lean -o "$out/research/$module.olean" "research/$module.lean"
done
for module in PrimeTupleUpperBound PrimeGapBrun PrimeTupleCleanup QuadraticGapPatterns QuadraticGapHeight QuadraticGapDiagonal; do
  "$(lean --print-prefix)/bin/leanchecker" -v "research.$module"
done
python3 -I -B research/check-gap-tails.py --primorial
python3 -I -B research/check-gap-tails.py --full
```

For every fixed real B, the proportion of prime starts with Gₙ ≤ B tends to zero. The proof uses the fixed-progression prime number theorem and Euler’s divergence of prime reciprocals. It still permits infinitely many approaches to six from above. [Unconditional prime-start density](PrimeGapDensity.lean)

The pinned Mathlib Selberg sieve (Arend Mellendijk) supplies normalized square weights and diagonalization of the main quadratic form. The tuple specialization bounds the sifted count for each nonzero modulus $P$ by a weighted sum over divisors $d$ of $P$. The term for $d$ uses the exact count of starts $n<X$ for which $d$ divides the product of the translates $n+a$. For $T=\{0,2\}$, $P=3$, $X=6$, only starts 2 and 5 survive. The divisibility counts for 1 and 3 are 6 and 4. With $w(1)=1$ and $w(3)=-1$, the weighted bound is exactly 2. [Finite tuple sieve](PrimeTupleSelberg.lean)

The complete-period root count $R_T(d)$ is multiplicative at coprime moduli. At each prime it counts the distinct offset residues, including collisions; above all offsets it is exactly $|T|$. For $X$ any natural number and $d>0$, the local count below $X$ differs from $X R_T(d)/d$ by at most $R_T(d)$. For a modulus having all prime factors at most $z$, at most $z+1$ exceptional initial starts must be added to the sifted count. For example, $T=\{0,2\}$ has one root modulo 2 and two modulo 3, hence two modulo 6 (0 and 4). Below 11 the count is four (0, 4, 6, 10), giving error $1/3$. [Exact local counts and interval error](PrimeTupleLocalCounts.lean)

For the Selberg denominator, let $r$ be the number of shifts, $B>0$ satisfy $B≥2r²$, and $M>0$ contain every prime up to $B$. For $MN≤Y$ the proof gives
$$
\sum_{\substack{1≤d≤Y^r\\d\text{ squarefree},\ (d,M)=1}}\frac{r^{\omega(d)}}d
\;≥\;\frac12\left(\frac{\log(N+1)}M\right)^r .
$$
The progression 1 modulo $M$ supplies the required harmonic mass. For $r$ coordinates, requiring a prime square in one coordinate, or a common prime in two, costs at most the unrestricted mass divided by the square of that prime. Summing over ordered coordinate pairs and integers above $B$ loses at most half the mass. A squarefree product has at most $r^{\omega(d)}$ ordered factorizations by coloring each prime by the factor it divides. [Harmonic bounds](PrimeTupleHarmonic.lean) · [Collision estimate](PrimeTupleCollisions.lean) · [Coloring proof](PrimeTupleColoring.lean) · [Denominator bound](PrimeTupleDenominator.lean)

For a good prime $p>2r$ beyond every offset, there are $r$ root classes. Give those classes weight $-1$ and the others weight $g_p=r/(p-r)$. Over a complete period, the mean is zero and the second moment is $g_p$. For example, $T=\{0,2\}$ at 11 has roots 0 and 9, giving mean $(-2+9·2/9)/11=0$ and second moment $(2+9·(2/9)^2)/11=2/9$. CRT makes the products of these weights for two distinct squarefree divisors orthogonal. The incomplete period costs at most $de$ for a pair of divisors $d,e$. The proof sums the square over all starts below $X$ and chooses divisors only up to $Z$. Each true prime tuple with starting prime above $Z$ contributes the square of the full denominator. Together with the logarithmic denominator estimate this proves the classical fixed-tuple upper bound unconditionally in Lean 4.36, and hence the requested bounded-gap rate. Each fixed tuple, or fixed pair of gap parameters, has its own constant and threshold. The bound allows infinitely many approaches to six. [Actual CRT correlation](PrimeTupleGoodKernel.lean) · [Choice of level](PrimeTupleSieveAsymptotic.lean) · [Unconditional rate](PrimeTupleUpperBound.lean)

### What a fixed quadratic block can establish

For a fixed finite set of required offsets $T$, removing occurrences with another prime at any one of finitely many offsets outside $T$ preserves the leading normalized count. The loss at each extra offset has an upper bound with one additional factor of $1/\log X$ by the unconditional tuple sieve. In particular, a positive fixed-pattern lower main term for $T_m=\{2j^2:0≤j≤m\}$ gives arbitrarily late *consecutive* quadratic blocks with no other prime through offset $2m²+8m+12$. Each $T_m$ is admissible. At an odd auxiliary prime a quadratic nonsquare gives a residue outside twice the squares, and at 2 the offsets are even. For $m=2$, the primes 1319, 1321 and 1327 are consecutive; the next is 1361, beyond the cutoff 1355. [Finite-pattern cleanup](PrimeTupleCleanup.lean) · [Consecutivity and verified example](QuadraticGapPatterns.lean)

Writing $q=p_n$, a clean block has the exact defect $2^m(G_n-6)=G_{n+m}-(4m+6)$. Its exit gap exceeds $8m+12$, so the defect is positive. At each *fixed* $m$, a positive base-pattern lower main term implies that for every fixed $K$ the proportion of clean occurrences with $G_{n+m}≤K$ tends to zero as the prime-height cutoff grows. This follows from the unconditional logarithmic rarity at the starting prime and the displayed identity. Pointwise Hardy–Littlewood estimates allow the first successful height and the terminal tail to grow with $m$ without a usable bound. [Conditional relative frequency](QuadraticGapPatterns.lean)

Two sufficient inputs for irrationality are (i) a Cramér-type bound $p_{i+1}-p_i≤C(1+\log p_i)^2$ and (ii) unbounded clean lengths $m$ for which one terminal prime obeys $1+\log p_{n+m}≤D m^b$ for fixed $D,b$. Both are hypotheses. Bertrand's postulate bounds each later logarithm by $\log p_i+j$, and the exact discounted second moment gives $G_i≤6C(1+\log p_i)^2$. Hence the terminal tail is polynomial in the matched length and the positive defect tends to zero after division by $2^m$. Even the larger allowance $1+\log p_{n+m}≤Da^m$ suffices for fixed $1<a<\sqrt{2}$, since the discounted bound is at most $6CD^2(a²/2)^m$. More generally any matched terminal-tail envelope $H(m)=o(2^m)$ suffices. [Checked conditional height criterion](QuadraticGapHeight.lean) · [Cramér's prime-gap paper](https://doi.org/10.4064/aa-2-1-23-46)

Johan Land's conditional construction already uses the quadratic offsets and the same empty exit interval. His growing-pattern argument controls the remaining tail by counting later primes, using mixed moments and averaging the total tail mass. The fixed-pattern cleanup and the first-occurrence-height criterion above use different explicit hypotheses. [Land's occurrence geometry](https://github.com/beetree/math_erdos_251/blob/495dbfee3f947af3fd64b0fd723715ea566c2fb0/Erdos251/OccurrenceGeometry.lean) · [Land's conditional assembly](https://github.com/beetree/math_erdos_251/blob/495dbfee3f947af3fd64b0fd723715ea566c2fb0/Erdos251/Conditional.lean)

### A diagonal Hardy–Littlewood hypothesis using only one added offset

Put $X_m=2^{m^6}$, $H_m=2m^2+8m+12$. Work in the half-open interval $[X_m,2X_m)$ for each sufficiently large $m$. The counting assumption asks for at least one half of the Hardy–Littlewood main term for the base $T_m$ and at most twice the main term for each admissible extension $T_m∪\{u\}$ with $0≤u≤H_m$, $u∉T_m$. Here the main term for $A$ is $\mathfrak S(A)X_m/(\log X_m)^{|A|}$. An inadmissible extension has no occurrences in this interval, since an obstructing prime is at most the cardinality of the extension and every translate exceeds it. The starting point and the extension offsets vary with $m$, so fixed-pattern Hardy–Littlewood supplies neither of the two uniform comparisons.

An elementary finite Euler-product bound gives $\mathfrak S(T_m∪\{u\})≤(H_m+1)\mathfrak S(T_m)$. At primes above the largest offset, the added residue is new and the correction factor is at most one. Smaller primes cost at most $p/(p-1)$ each. The product over all integers from 2 through $H_m+1$ telescopes to $H_m+1$. For a rational-arithmetic check, use $T=\{0,2,8\}$ and $u=6$. At primes 2, 3, 5, 7 the four correction factors are $2,3/2,5/8,7/8$. Their product is $105/64$. Using $u=4$ instead makes the factor at 3 zero. Land's general single-extension estimate in terms of the difference product is stronger. [Elementary diameter bound](PrimeTupleEulerRatio.lean) · [Land's single- and mixed-extension estimates](https://github.com/beetree/math_erdos_251/blob/495dbfee3f947af3fd64b0fd723715ea566c2fb0/Erdos251/PatternExtensionUpper.lean)

The total number of contaminated starts is at most $4(H_m+1)^2/\log X_m$ times the base count. This factor is strictly below one for $m≥100$. The base lower estimate is strictly positive, so a clean block exists whenever the two counting estimates hold at such an $m$. Its terminal prime satisfies $1+\log p_{n+m}≤4m^6$. The usual prime Euler products converge for every fixed finite tuple, are nonnegative, and are strictly positive precisely for admissible tuples. Lean therefore needs two conjectural inputs for irrationality here: the stated diagonal prime counts, and the Cramér-type gap bound controlling the subsequent infinite tail. [Euler convergence and positivity](PrimeTupleEulerConvergence.lean) [Finite count comparison and explicit height](QuadraticGapDiagonal.lean) · [Conditional tail bound](QuadraticGapHeight.lean)

### Modular gap blocks and the terminal tail

Let $g_i=p_{i+1}-p_i$, $G_i=\sum_{j\ge0}g_{i+j}/2^{j+1}$, and
$A_{n,L}=\sum_{j<L}2^{L-1-j}g_{n+j}$. For every rational candidate
$S=a/b$ in lowest terms, where $S=\sum_{n\ge0}p_n/2^{n+1}$ and $p_0=2$, all $bG_n$ are integers. Iteration gives
$2^L G_n=A_{n,L}+G_{n+L}$. Consequently
$b(G_{n+L}+(A_{n,L}\bmod 2^L))$ is a **positive multiple** of $2^L$.

In particular the residue vanishes if gap $j$ of the block is divisible by
$2^{j+1}$, counting from $j=0$. A run of $L+1$ primes in one class
modulo $2^L$ suffices. Shiu supplies such runs separately for each fixed
modulus and length. Irrationality follows if, for every $B\ge1$, one of
these blocks satisfies $B G_{n+L}<2^L$. Which ending primes have a
sufficiently small *subsequent* weighted gap tail remains open. The terminal
tails may grow along the proposed sequence. The modulus in the sufficient
Shiu condition grows with the block length.

For a hand check, the consecutive primes 2237, 2239, 2243, 2251, 2267 have
gaps 2, 4, 8, 16. A forward 192-gap enclosure gives
$3.779266<G_{2267}<3.779267$, naming the tail here by its starting prime.
Thus this block excludes denominators 1 through 4. Among starting and ending
primes below one million, one 64-gap block runs from 994471 to 995377 and has
$A_{n,64}\bmod 2^{64}=32906508669028$. Its terminal tail lies strictly
between 7.693609400701 and 7.693609400702, which excludes denominators
through 560580. A second certificate computes the starting tail directly:
it lies strictly between 19.000001783865 and 19.000001783866. The earlier
large orbit census gives a stronger overall finite denominator bound. The
modular test singles out a particular sufficient condition for irrationality.

Run `python3 -B research/check-gap-tails.py --congruence-exits` for the
million cutoff and independent local forward bounds.
[General inequality and criterion](GapCarry.lean) · [Finite certificate](GapCarryFixture.lean).

A finite way to test the missing terminal assumption is to enumerate J further
gaps. If the endpoint index is t and the new final prime is u, the numerator
$A_{t,J}$ gives
$$
  G_t \le \frac{A_{t,J}+16((u+4)^2+2(u+4)+3)}{2^J}.
$$
Here $G_{t+J}\le T_{t+J}$ and the index $t+J\le u$. Thus any finite packet
satisfying $B(A_{t,J}+16((u+4)^2+2(u+4)+3))<2^{L+J}$ suffices after a
zero-residue block. The fixed-modulus Shiu theorem supplies the preceding
congruences; it imposes no bound on this packet or on the terminal fraction.
The more general finite test also accepts a nonzero residue R if the left side
has room for the additional term $B2^J R$.
[Finite-packet theorem](GapCarryPackets.lean).

For every $L\ge2$ and every lower bound on the prime index, the prepared
4.33 Shiu adapter supplies an actual run of $L+1$ primes congruent to one
modulo $2^L$ whose very next prime leaves the class. The departure follows by
taking the first subsequent prime outside the class; primes in class $2^L-1$
occur arbitrarily late. Thus the terminal test can be applied at a genuine
exit. The size of the tail starting at that last congruent prime is the open
joint constraint. [Formal exit theorem](external/GapCarryShiu.lean).

### Counting exits and controlling their following gaps

Fix $L\ge2$ and $q=2^L$. Two distinct right exits consume disjoint
strings of $L+1$ primes in class one: the first prime after the earlier
string is outside that class. Consequently PNT in arithmetic progressions
bounds the upper proportion of exits among all prime indices by
(1/$(L+1)\varphi(q)$).

There is also a height-count lower bound on paper. Fix $0<\varepsilon<5/12$.
In each box of length $C_{L,\varepsilon}X^{7/12+\varepsilon}$ in
$[X,2X]$, use the first third for a masked admissible tuple giving
$L+1$ consecutive primes in class one. Use the last third for a prime
in class $q-1$. The fixed affine dilation in the mask is absorbed into
the box constant and the fixed offset span into the middle buffer. Take
the first departure after the first string. Disjoint boxes give distinct
exits, hence at least a constant times $X^{5/12-\varepsilon}$ exits per
dyadic shell for sufficiently large $X$. The analytic input here is
Maynard's Theorem 3.4 with fixed parameters and the CRT masking argument.
Its constants and onset depend on the string length.
[Maynard, Dense clusters of primes in subsets](https://doi.org/10.1112/S0010437X16007296),
[CRT mask](ThirdGridPrimeClusters.lean).

Theorem 3.3 of the same paper counts congruent strings of small internal
span. Several starting positions can have the same first departure. Its
positive-proportion conclusion for starts therefore supplies no such
conclusion for right exits. For fixed $B,L$, starts with
$G_{n+L}\le B$ have relative frequency zero inside *any* set of starts
having positive lower prime-index density. This also applies to right
exits if their lower prime-index density is positive. The power lower
bound above is too small to compare with the available upper bounds
$O_{B,A}(X/(\log X)^A)$ on small tails. These comparisons allow infinitely
many useful exits and give no uniform bound for thresholds growing with
$L$. The needed simultaneous small terminal packet remains open.
[Rarity implication](GapExitRarity.lean).

An increasing integer countermodel agrees eventually with the actual prime
list modulo every fixed modulus, agrees on any prescribed initial segment
and preserves the modulo-four word. Its weighted sum is rational, even
though all spans of up to $n$ gaps at index $n$ change by
$o(\log p_n)$. Thus an internal span bounded by
$(\varepsilon/2)\log p_n$ transfers to a span bounded by
$\varepsilon\log x_n$ for the model. The construction permits composite
entries. Bounded internal spans in the Banks–Freiberg–Turnage-Butterbaugh
theorem impose a stronger internal condition, but their theorem controls
no gap beyond the last selected prime.
[Countermodel](GapExitObstruction.lean),
[consecutive primes in tuples](https://arxiv.org/abs/1311.7003).

The finite disjointness inequality and the extraction of distinct exits from
disjoint height boxes are kernel-checked. The latter takes a congruent string
and a later outside-class prime in each box as input. To apply Theorem 3.4,
use two fixed masked admissible tuples. Within each assigned third restrict
the affine parameter to values whose entire fixed offset span fits.
For a mask of dilation $W$ this leaves $H/(3W)+O(1)$ parameter values
at height comparable to $X/W$, sufficient for both masks on increasing the
fixed box constant. [Finite counting theorems](GapExitCounting.lean).

### Can a shared diagonal in the gap tails detect irrationality?

At two points one unit apart, the tensor sharing one index of size $d$ is
the identity matrix $I_d$ and has wire cost $\log_2 d$. The arithmetic tensor
theorem considers tensor powers of a *fixed* target. It needs a decomposition
into a sum of $2^{o(n)}$ restrictions of wire products with total entries in
$2^{-b_n}\mathbb Z$, a term divisible entrywise by $2^{q_n}$ ($q_n\ge1$,
$b_n/q_n\to0$), and a real error tending to zero relative to the norm of the
tensor power. To get a contradiction a rationality assumption would have
to supply a strict cost saving that persists under tensor powers.
[Arithmetic tensor geometry, Theorem 1.1 and Corollary 1.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=2)

One direct construction takes consecutive discounted tails $G_n$ and stacks
overlapping windows as the rows of a matrix. A single rational model realizes
the exact diagonal for *every* dimension. Put $C_n=6$ at squares (including
zero) and $C_n=4$ elsewhere. Set $g_n=2C_n-C_{n+1}$ and
$x_n=3+\sum_{i<n}g_i$. These positive even gaps are at most eight. Discounted
telescoping gives $G_n=C_n$ at every index and
$\sum_{n\ge0}x_n/2^{n+1}=3+C_0=9$.
For $d\ge1$, set $t=2d+1$ and $a=t^2-(d-1)$. The window
$[a,a+2d-2]$ contains the single square $t^2$. Row $i$, column $j$ uses
$G_{a+i+d-1-j}$ for $0\le i,j<d$. At $d=3$ this takes indices 47 through
51, with 6 at 49. The matrix has diagonal 6 and all six off-diagonal
entries 4. Subtracting four entrywise and dividing by two gives $I_3$.
Lean proves the exact identity at every dimension. In the zero-error integral
case, reducing $I_d=Z+2B$ modulo two also shows $\det Z$ is odd. Thus integer
carries can realize the positive-cost target itself and any exact such $Z$
still has full rank. The general approximate cost bound is used only from
the cited paper.
[Model, identity windows and determinant](GapTensor.lean) ·
[Offline replay](check-gap-tensor.sh)

The prime-like countermodel above answers a different question. Prescribing
a sufficiently long prime prefix fixes the integer numerators of any finite
collection of specified gap packets, while a rational completion can still
preserve the given residues. On the same completion, for *each fixed* modulus
$m$, there is a cutoff $n_m$ such that **all** starts $n\ge n_m$ and **all**
lengths $L$ have packet numerator congruent to that of the genuine primes
modulo $m$. The cutoff is independent of $L$; it may depend on $m$. This
still allows the varying modulus $2^L$ in the terminal test to escape control.
The model can obey any prescribed diverging upward displacement allowance.
Its *infinite* exit tails need not agree with the prime tails.
[Finite and all-length modular packet transfer](GapTensorPackets.lean). The outstanding test is to use additional arithmetic of
the actual primes to construct a cheaper decomposition with controlled
exit tails. The square model constrains the proposed rank test and supplies
no conclusion about the value of the actual prime series.

**How slowly can the test modulus grow?** Choose a diverging displacement
allowance $h(n)$ and an initial prime prefix. One rational completion then
works for every prescribed diverging upper envelope $U(n)$. Given $U$,
there is a nondecreasing $L(n)\to\infty$ such that, for all sufficiently
large $n$ and every $s\ge n$, we have $L(n)\le U(s)$ and $2^{L(n)}\le h(s)$.
Modulo $2^{L(n)}$, the positions agree at $s$ and the packet numerators agree
for **every** length starting at $s$, in particular for length $L(n)$.
The proof inverts the eventual cutoffs of the fixed-modulus congruences.
For instance, choosing $h(n)=\lfloor\sqrt{\log p_n}\rfloor$ keeps the
displacement $o(\log p_n)$ on this same rational completion. The selected
$L$ can grow more slowly than any particular diverging cap proposed in
advance. Taking $U(n)=n$ first gives one model-dependent horizon: every subsequently
prescribed exponent below that horizon is also masked by divisibility.
This quantifier does not give agreement for $L=U$ or for every
prescribed length satisfying $2^L\le h$.
[Simultaneous dynamic-mask theorem](GapTensorDynamic.lean)

The converse has a concrete threshold. If the termwise test modulus
eventually exceeds the actual upward displacement, termwise congruence
forces eventual equality. If only gaps are tested, congruence of the
single-step gaps at every sufficiently late index forces a constant
translation when the modulus at each index exceeds *both* adjacent
displacements. In either case the two full weighted series differ by a
dyadic rational, as the finitely many early differences and the constant
tail have dyadic sums. This gap converse requires the one-step test; the
single packet of length $L(n)$ alone need not contain that information.
In applying the construction to a specified modulus, its underlying
schedule makes displacements multiples of the window modulus $\mu$ and requires a
period $P$ with $2\mu\varphi(P)\le P$ and a displacement allowance at
least $2P$. Its qualitative existence theorem gives no numeric threshold
for a given $U$.
For a hand check of strictness, take $y_n=4n+3$ and
$x_n=y_n+2(n\bmod2)$. The gaps agree modulo two while displacements
alternate between zero and two.
[Displacement converses](GapTensorDynamic.lean) ·
[Window modulus and dilution](../RokickiConstant/General/ErdosMultiscaleCountermodel.lean)

### The generating series of the full primes

Write $H_0(z)=3+5z+7z^2+11z^3+\cdots$ and $H_1(z)=zH_0(z)$.
Since the Erdős mean starts with $2/2$, the two normalizations give
$H_0(1/2)=4(S-1)$ and $H_1(1/2)=2(S-1)$. The coefficients of
$U=(H_0-1/(1-z))/2$ are the integers $\lfloor r_n/2\rfloor$ for the
successive odd primes $r_n$. Reducing $U$ modulo two recovers the unshifted
Rokicki digits $1,0,1,1,0,\ldots$ exactly. Multiplying by $z$ reinstates
the zero constant coefficient in the original digit series.
[Definitions and specialization](PrimeCoefficientSeries.lean).

For any prime $p$ dividing a fixed integer radix $b\ge2$, the classes
$1,-1$ modulo $2p$ yield distinct coefficients $0,-1$ in $U$ modulo $p$.
This includes $p=2$. The proof counts classes using the actual prime
indices including the initial prime 2, then removes that one term to obtain
the odd-prime indexing. Shiu supplies arbitrarily long zero runs. PNT in
arithmetic progressions puts a nonzero coefficient in each sufficiently
late block $[jb^m,(j+1)b^m)$ for fixed $j>0$. Reduction and lifting imply
that $1,H_0(z),H_0(z^b),H_0(z^{b^2}),\ldots$ are jointly linearly
independent over $K(z)$ in any characteristic-zero field $K$.
[Kernel obstruction](PrimeCoefficientMahler.lean) ·
[Dilation independence](PrimeCoefficientDilates.lean).

The complex series converges exactly on the open unit disk. The integer
coefficients and nonrationality therefore also give the unit circle as
a natural boundary by the classical Pólya–Carlson theorem. The analytic
dichotomy in this deduction is a literature input. Whether the particular
real value $H_0(1/2)$ is irrational is still the Erdős #251 question.
[Exact convergence disk](PrimeCoefficientRadius.lean) ·
[Carlson–Pólya theorem and proof](https://people.math.ethz.ch/~airibar/Polya_Carlson.pdf).

Flajolet, Gerhold and Salvy proved that the sequence of successive primes is
non-holonomic. The natural boundary also excludes a nontrivial linear differential equation
with polynomial coefficients on paper. An ordinary point of such an equation
permits local analytic continuation, and its leading polynomial has only
finitely many zeros.
[Flajolet, Gerhold and Salvy, 2005](https://doi.org/10.37236/1894).


At the primes 3, 5, 7, 11 and 13, the coefficients of $U$ are 1, 2, 3,
5 and 6. Over the binary field $H_0$ reduces to $1/(1-z)$, while $U$
reduces to the unshifted Rokicki series. For odd $p$, knowing $U$ modulo
$p$ recovers $H_0$ modulo $p$ by multiplication by two and addition of
the geometric series. The independent [Christol proof](external/PrimeCoefficientTranscendence.lean)
lifts transcendence of the normalized series modulo two to characteristic
zero before undoing this affine normalization.

The unrestricted [Pólya–Carlson statement](IntegerSeriesBoundaryTargets.lean)
allows arbitrary integer coefficients and makes no boundary-convergence
assumption. The prepared sources and Mathlib pins contain no identified proof
of that general input. The [Rule30PrizeKit catalog](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/CATALOG.md)
identifies its checked Szegő theorem as the binary-coefficient result.

There is also a Frobenius proof covering every prime. In characteristic $p$
the substitutions $z\mapsto z^{p^j}$ give the powers $U^{p^j}$. Their linear
independence contradicts finite dimension if $U$ is algebraic. Hence $U$ is
transcendental at every prime, and $H_0$ is transcendental at every odd prime.
Lifting the raw reduction at 3 gives a second characteristic-zero proof
without importing Christol. On the prepared 4.33 pin, the unrestricted
Pólya–Carlson dichotomy is the sole hypothesis of the natural-boundary
wrapper. [Frobenius and boundary theorems](external/PrimeCoefficientFrobenius.lean).

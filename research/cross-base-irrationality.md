# Irrational sums and differences of the binary and sparse-base values

Authors: Eric Vergo, OpenAI Codex.

**For every integer k ≥ 2, every positive integer m and every integer v, both ρ + m2ᵛF(2⁻ᵏ) and ρ − m2ᵛF(2⁻ᵏ) are irrational.** The coefficient of degree j + 1 in F is one exactly when the j-th odd prime, starting at three, is congruent to three modulo four. Thus F(1/2) = ρ and F(1/4) reads the same digits in base four. The generic digit sequence needs only a zero-one alphabet, arbitrarily long zero runs and a positive limiting mean. For the original odd primes the mean is 1/2, and the consecutive-prime theorem supplies the zero runs. The unconditional Lean 4.33 adapter states both the generating-series form and the original integer-form target. [Generic theorem and integer target](CrossBaseSignedDyadic.lean) · [Prime adapter](external/CrossBaseIrrationality.lean) · [Prime inputs](external/PrimeDigitInputs.lean)

## Why the odd-coefficient proof covers every signed dyadic coefficient

Absorb the powers of two in m into v. Removing n leading digits raises the sparse coefficient in the resulting irrationality statement by a factor of 2^((k−1)n); prepending n zeros supplies its inverse. Both preserve long zero runs and limiting digit mean. The difference between the two prefix digit sums at length N is at most n, so their means differ by at most n/N. Hence an arbitrary exponent v reduces to the remainder u modulo k−1, including when v is negative. [Prefix shift and padding](CrossBaseShiftedSlopes.lean) · [Preservation of digit mean](CrossBaseMeanShifts.lean)

For the remaining multiplier m2ᵘ with m odd and 0 ≤ u < k−1, choose H such that m divides M = 2ᴴ−1. A sparse predecessor y lies on the grid of denominator 2ᵘmM. One digit in base b = 2ᵏ clears 2ᵘ. The modular orbit argument then forces the shifted word to be H-periodic. To see why the initial digit already belongs to that period, put V = w₀ − w_H, J = bᴴ−1, P equal to the initial H-digit base-b integer, and A = 2ᵘTy for T = mM. The two tail identities give

$$
T V = 2^{k-u}(2^u T P - J A).
$$

The right side is even, T is odd and V belongs to {−1, 0, 1}. Thus V = 0. This proves that the original sparse word has period H and puts its binary reading back on the same M-grid. Either constant endpoint satisfies the same identity. The hypothesis only requires integral A on the specified grid; the numerator and grid denominator may have common factors. The finite one-sided cycle and digit-growth contradiction below now apply with slope ±m2ᵘ without further changes. [Denominator and parity lemma](CrossBaseSparseDenominator.lean) · [Residual slope assembly](CrossBaseOddSlopes.lean)

## Power-of-two coefficients from runs alone

Removing t common leading digits multiplies the binary and sparse readings by 2ᵗ and (2ᵏ)ᵗ up to integer prefixes. Prepending t zeros divides them by those factors. Either operation preserves arbitrarily long runs of both digits. It suffices to prove the result for the least nonnegative remainder r of v modulo k−1, including when v is negative. [Shift and padding proof](CrossBaseShiftedSlopes.lean)

For these remaining exponents, 0 ≤ r < k−1. Put s = ±2ʳ. Then |s| < 2ᵏ−1 and 2s divides 2ᵏ as an integer. At a rational offset phase of period H use the grid with denominator 2(2ᴴ−1). A state is a grid point approached from both sides by binary tails on **every** index progression of positive multiples of Hkʲ, j ≥ 0. The two long-run hypotheses put zero in this finite set. A target realized at depth j+1 gives a sparse predecessor at depth j. Since the affine sparse readings lie in an interval of width |s|/(2ᵏ−1) < 1 and these sets are nested, the unique two-sided lift is the same at every depth. [Common predecessor at all depths](CrossBaseDeepPredecessor.lean)

Write M = 2ᴴ−1 and b = 2ᵏ. The relation x ≡ c + sy gives 2Msy integral. Since 2s divides b and M divides bᴴ−1, the sparse reading is on the period-H grid after one initial digit. Its binary reading is therefore on the grid of denominator 2M. Two-sided sparse approach also forces every binary tail of this word to lie strictly between zero and one, so there is no ambiguous binary expansion. Compression supplies a strictly interior predecessor at every depth. A deterministic map from these interior states cannot cover the finite set which also contains zero. [Transient digit coding](CrossBaseTransientCoding.lean) · [Finite contradiction](CrossBasePowerSlopes.lean)

## The full-width multiplier

For every k ≥ 2 the two combinations ρ ± (2ᵏ−1)F(2⁻ᵏ) are irrational. In particular both ρ + 3F(1/4) and ρ − 3F(1/4) are irrational. Irrationality of 3F(1/4) alone already follows by rational scaling. [Prime theorem and explicit base-four statement](external/CrossBaseIrrationality.lean)

Put b = 2ᵏ and m = b−1. The interval of possible signed sparse readings has width one. Its endpoints coincide modulo one at the rational intercept phase c. At every other point the two-sided lift is unique across all index depths. At the cut assign the binary predecessor zero. Every interior predecessor determines its target because its binary digits determine its sparse reading. The zero predecessor determines the cut. A choice of predecessor for each target is therefore an injection from the finite state set into itself, hence a bijection. This also proves that c modulo one belongs to the state set. [Endpoint lift](CrossBaseFullWidth.lean) · [Finite state argument](CrossBaseBoundarySlopes.lean)

Let N be the least positive common grid period of the state set, so multiplication by 2ᴺ−1 makes every state integral. For an interior edge the normalized sparse value (b−1)Y is on this same grid. Its binary expansion repeats each original digit k times. A nonconstant periodic stretched word has a transition, and every transition in it occurs at a block boundary. Hence k divides N and the original word has period N/k. If c were nonintegral, the edge into zero would be interior, forcing k to divide N. Surjectivity would put every predecessor on the grid of period N/k, including the exceptional predecessor zero. This contradicts minimality of N. Thus the phase is integral and the intercept is dyadic. The prime-digit mean and long zero runs then rule out each sign of this dyadic intercept. [Digit repetition and period descent](CrossBaseRepeatedDigits.lean) · [Prime obstructions](CrossBaseBoundaryPrimes.lean)

## Odd coefficients of arbitrary size

For every k ≥ 2 and positive odd integer m, both ρ + mF(2⁻ᵏ) and ρ − mF(2⁻ᵏ) are irrational. At base four this includes ρ ± 5F(1/4). More generally the digits may be any zero-one sequence with arbitrarily long zero runs and a positive limiting mean. The mean ensures a one occurs after every cutoff. No run of consecutive ones is required. [Generic odd slopes](CrossBaseOddSlopes.lean) · [Prime statements](external/CrossBaseIrrationality.lean)

Choose a phase period H so that m divides M = 2ᴴ−1. States record a point on the M-grid and one side from which actual binary tails approach it, on indices divisible by Hkʲ at every depth j. Each side of a point in a bounded affine interval, translated modulo one, has a single lift that works at every depth: the possible integer translates form a finite set, so one translate recurs along arbitrarily deep and close approximations. Uniqueness of the lift is unnecessary. The sparse predecessor lies on the grid of denominator mM. The modular orbit bound below proves that its digits have period H. Reading that word in binary supplies a predecessor on the original M-grid. At the endpoints genuine one-sided approach distinguishes zero from one. [Common one-sided lift](CrossBaseOneSidedLift.lean) · [Enlarged grid coding](CrossBaseWideCoding.lean) · [Wide predecessors](CrossBaseWidePredecessor.lean)

Each predecessor determines its target, including its side. Finite surjectivity gives a cycle that returns to the zero word. A sufficiently long actual zero run at an H-aligned start follows the cycle with prefix agreement increasing from C+kᵗ to C+kᵗ⁺¹ as the start index is multiplied by k. Indeed sparse readings of words with L equal initial digits differ by at most b⁻ᴸ. Away from the endpoints the binary M-grid supplies the necessary separation from each binary digit boundary. At zero or one the prescribed side determines the correct representative. On every return to zero, all digits in a block of length at least kᵗ are zero. Positive limiting mean forces a one in such blocks for large t. [Finite return](CrossBaseWideCycle.lean) · [Quantitative transport and density contradiction](CrossBaseCycleGrowth.lean)

## A direct phase-cycle argument on paper

An alternative proof carries the signed exponent through the index map n ↦ kn−v. The formal proof above reduces the exponent before constructing the finite cycle and then uses n ↦ kn. The following description records the direct phase-cycle argument separately.

The proof uses only a binary sequence with arbitrarily long zero runs and an asymptotic digit mean δ > 0. Such a sequence is not eventually periodic. Its binary tails Xₙ and its base-b tails Yₙ are therefore irrational. The index n counts digits removed. For any infinite binary word W let x(W) and y(W) denote its values after the binary point in bases two and b respectively. For periodic words keep the all-zero and all-one words distinct.

Suppose that ρ = r + ε m 2ʷ F(1/b), with r rational, ε equal to 1 or −1, m positive odd and w an integer. At every sufficiently large n put i = kn−w. Removing integer prefixes gives

$$
 X_i=\{2^i r+εmY_n\}.
$$

Here braces denote fractional part. Write q for the odd part of the denominator of r. For large i the fractional part of 2ⁱr depends only on i modulo the order of two modulo q, with period one if q = 1. Choose H ≥ 1 such that both m and q divide M = 2ᴴ−1. In particular the offset phase depends only on i modulo H.

## A rational sparse tail on a fixed grid

Suppose y = a/(mM) is the value of an infinite word in base b using only zero and one. Its shifts satisfy {bʲy} ≤ 1/(b−1). This also holds when y = 0 or y is the all-ones sparse value. Write bᴴ = 1+MJ. Since m divides M, the binomial expansion gives (bᴴ)ᵗ ≡ 1+tMJ modulo mM for every t ≥ 0. If m does not divide Ja, the orbit of a modulo mM along these powers consists of at least two equally spaced points on that grid. At least one point has normalized residue ≥ 1/2, contradicting 1/(b−1) < 1/2. Hence (bᴴ−1)y is integral. Its sparse digits repeat with period dividing H: the reduced denominator is odd, and the repeated H-digit numerator for denominator bᴴ−1 gives the usual expansion. The case y = 0 is immediate. Reading these same digits in binary gives a periodic word on the grid with denominator M. Lean checks the arithmetic step with the weaker requirement that the orbit be strictly below one half. Its proof shows that an additive progression confined to that interval has constant successive differences even as ordinary integers, and hence is constant. [Grid period theorem](CrossBaseGridPeriod.lean)

## Finite predecessors force a return to a zero run

The map on start phases modulo H is φ(n) = kn−w. Choose any cycle of this finite map and keep only phases on this cycle. For k = 2 one may simply take the single fixed phase w modulo H. A state records an H-periodic binary word W, a side of approach to x(W), and a phase on the chosen cycle. It is realized when some sequence of starts tending to infinity in that phase has Xₙ tending to x(W) strictly from that side. At the all-zero and all-one words only the interior side can occur. Arbitrarily long zero runs give a realized zero state in every chosen phase: trimming at most H digits suffices to put their starts in that phase.

The deterministic forward operation initially allows arbitrary periods in its codomain. The new phase is φ(n). Replace x(W) by the fractional part of 2ⁱr + εm y(W), keeping the limiting side. If the image is an integer, approach from above gives the all-zero word and approach from below gives the all-one word. At every other point the image has a unique periodic binary expansion, since its denominator is odd. Converting binary words to base b preserves their order, and multiplication by ε determines the new side. The operation maps realized input states to realized output states.

Every realized H-periodic state has a realized H-periodic predecessor. Suppose the target phase is p and let p′ be its predecessor on the chosen phase cycle. Given a realizing sequence of starts i, add a shift sH with 0 ≤ s < k so that i+sH ≡ kp′−w modulo kH. Such a shift exists because i already has the correct residue modulo H. Pass to a subsequence with s fixed. This shift preserves the limiting word, its side and the phase: the word is H-periodic and multiplication by 2^(sH) rotates it through whole periods. At a constant endpoint keep the one-sided limit. Now n = (i+sH+w)/k has phase p′.

Pass to a subsequence making Yₙ converge to y. Compactness of binary words gives limiting digits with sparse value y. The tail identity and fixed phase give εm y congruent modulo one to x(W)−2^(i+sH)r, with both right-hand terms on the grid of denominator M. Thus y is on the grid of denominator mM. The preceding lemma puts its digits in an H-periodic word. The actual tails are irrational, so a further subsequence approaches the compressed binary value strictly from one side. This realizes a predecessor; its forward image is exactly the target state, including at an integral image.

Starting at the zero state, choose predecessors repeatedly. There are finitely many H-periodic words, sides and phases. A repetition occurs. Following the deterministic forward operation from that repetition puts the original zero state on the cycle. All states on this cycle are H-periodic. The finite-set implication is also available as a checked theorem on an arbitrary ambient space. [Finite predecessor lemma](CrossBaseFiniteStates.lean)

## From the cycle to a contradiction on actual primes

Realization alone concerns limits. To transfer a *single* long prime run along the cycle, fix an integer C with 2ᶜ > Mm/(b−1). If the actual tail agrees with a cycle word for L digits and lies on its specified side, its sparse value differs by at most b⁻ᴸ/(b−1), on that same side. The next binary tail is consequently within m b⁻ᴸ/(b−1) modulo one of its cycle value. A nonintegral grid value h/M has distance at least 1/(M2ᴷ) from every binary cell boundary of depth K. For K = kL−C ≥ 0 this proves agreement for the next K digits, with the required side. At an integral image the specified one-sided interval gives exactly K zeros or K ones. The new index and phase are the ones in the forward operation, so the argument iterates.

Choose a zero run in the realized phase long enough that L₀ > C/(k−1)+1, starting at n₀ sufficiently large. Set nₑ₊₁ = knₑ−w and Lₑ₊₁ = kLₑ−C. Then nₑ grows proportionally to kᵉ and Lₑ ≥ kᵉ. Whenever the cycle returns to the zero state, the entire length-Lₑ block starting at nₑ is zero. On the other hand the count of ones below N is δN+o(N). Subtracting at nₑ+Lₑ and nₑ shows that the mean on these blocks tends to δ > 0. This contradiction completes the paper argument. For the original ρ the zero runs come from the prime-run theorem and δ = 1/2 from the prime number theorem in progressions. [Locally checked digit inputs](external/PrimeDigitInputs.lean)

## The checked bilateral argument for unit slopes

Write b = 2ᵏ, with k ≥ 2. Suppose ρ = r + εF(1/b), where r is rational and ε is either sign. Some positive H gives a constant value c modulo one for 2ⁱr at all positive multiples i of H, with (2ᴴ−1)c integral. This also handles even denominators. Let S consist of the points of the grid of denominator 2ᴴ−1 in [0,1) that the binary tails at these indices approach strictly from both sides modulo one. Arbitrarily long zero and one runs put 0 in S. At zero the approach from below uses a binary tail just below one with one subtracted. [Rational phase](CrossBaseRationalPhase.lean) · [Zero state and phase refinement](CrossBaseBilateralPhase.lean)

For x in S, increase the index modulus to kH. Given a witness at i = Hj, advance t = k − (j mod k) whole periods. The new index is divisible by kH and the signed error is multiplied by 2^(Ht), which is positive and at most 2^(Hk). This preserves the side because (2^(Ht)−1)x is integral. At i = kn the rational relation gives the circle identity Xᵢ ≡ c + εYₙ, and n is a positive multiple of H. The values c + εYₙ lie in an interval of width at most 1/(b−1) ≤ 1/3. All sufficiently close witnesses on the circle therefore use a single integer translate. The resulting sparse point y lies strictly between 0 and 1/3 and is approached by actual sparse tails from both sides. [Unique bilateral lift](CrossBaseBilateral.lean) · [Sparse predecessor](CrossBaseBilateralPredecessor.lean)

The congruence x ≡ c + εy puts (2ᴴ−1)y on the integers, so (bᴴ−1)y is integral too, since 2ᴴ−1 divides 2^(Hk)−1. Compactness of the space of zero-one words gives a word with sparse reading y. Its first H-digit shift has the same sparse value, hence the word is H-periodic. Reading it in binary gives a point v on the original grid. Actual binary tails approach v from both sides, so 0 < v < 1 and v belongs to S. A nonconstant periodic binary word is determined by its binary value, including its sparse reading. Consequently v determines x modulo one and hence in [0,1). Every x in S would be the image of an element of S other than zero. Such an image cannot cover the finite set S. [Sparse coding](CrossBaseSparseCoding.lean) · [Strict two-sided transfer](CrossBaseBilateralCompression.lean) · [Finite contradiction and both signs](CrossBaseIrrationality.lean)

For general m < b−1 the same uniqueness of the sparse lift works on paper because the interval has width m/(b−1) < 1. The phase and period requirements for general dyadic coefficients are those in the preceding sections.

For full rational linear independence of 1, ρ and F(1/b), the remaining slopes in ρ = r + cF(1/b) have an odd prime in the reduced denominator of c. Division by that odd factor can give several forward states for a given sparse word. The deterministic-cycle step above needs a further argument in that case.

## A coprime-grid obstruction for rational slopes

For k ≥ 2 put b = 2ᵏ. If L is positive and gcd(q,2ᴸ−1) = 1, both qρ + F(1/b) and qρ − F(1/b) differ from every A/(2ᵗQ) with t ≥ 0 and Q dividing bᴸ−1. This holds for every binary word with arbitrarily long runs of both digits. The sparse limit word lies on the grid of denominator bᴸ−1 and therefore has period L. Its binary reading belongs to the smaller grid of denominator 2ᴸ−1. Bézout's identity makes multiplication by q injective modulo one on this smaller grid. Thus a strictly interior predecessor uniquely determines its target; the finite set of targets also contains zero and cannot be covered by those predecessors. The index period can be a larger multiple of kL to clear the power of two in the intercept. [Finite-grid proof](CrossBaseCoprimeGrid.lean) · [Prime statements](external/CrossBaseCoprimeGrid.lean)

For q=3 and b=4 the condition holds whenever Q divides 4ᴸ−1 for some odd L. For odd Q>1 this says that the multiplicative order of four modulo Q is odd. For instance 9 divides 4³−1, so neither 3ρ + F(1/4) nor 3ρ − F(1/4) equals A/(9·2ᵗ), for every integer A and t ≥ 0. Irrationality of these two combinations with an arbitrary rational offset remains open. The dyadic coefficient theorem concerns ρ ± 3F(1/4); moving the three to the binary term changes the slope to ±1/3.

### An exact local criterion for rationality

For $s=1$ take the difference $3ρ-sF(1/4)$, and for $s=-1$ the sum.
Write $h_i=0$ or $3$ if the three digits at $2i$ are 000 or 111,
respectively. Otherwise set $h_i=1+d_{2i}$. Put
$$
H_i=h_{i+1}-4h_i+3(2d_{2i}+d_{2i+1}), \qquad c_i=d_i-sH_i.
$$
The [prime value](external/CrossBaseLocal.lean) is rational iff
$c_i$ [eventually agrees](CrossBaseLocalTargets.lean) with a periodic binary word.

* Forward, assume arbitrarily long runs of both digits. The periodic sparse
  predecessor and [phase transfer](CrossBaseLocalGrid.lean) give a
  periodic binary word $w$ with $3X_{2i}-s(Y_i-Y_i(w))$ integral for
  $2i≥t$ when the value is $A/(2^tQ)$, $Q$ odd. Here $X$ and $Y$
  are the binary and base-four tails. The integer lies within one third
  of $3X_{2i}$, so the [three bits](CrossBaseLocalCarry.lean) identify it
  as $h_i$. Comparing adjacent indices gives $c_i=w_i$.
* Conversely, $R_i=3X_{2i}-sY_i-h_i$ is bounded and
  $R_{i+1}=4R_i+s c_i$. If the integer correction repeats with period
  $L>0$ from $N$, the differences $R_{i+L}-R_i$ quadruple and hence
  vanish. This gives a [denominator representation](CrossBaseLocalConverse.lean)
  over $4^N(4^L-1)$, possibly reducible. No run hypothesis is used.

The words 0010010 and 1101101 contain 0010 and 1101 respectively
at offsets zero and three. One start is even, giving $H_i=-2$ or $2$,
impossible when $2i≥t$. Thus a start $j$ forces $j<t$.
Likewise 1000010 and 0111101 have impossible five-bit prefixes
at even starts and impossible four-bit suffixes at odd starts.
[Every six-bit block](CrossBaseFourExample.lean) has a cyclic extension
of period eight passing $|H_i|≤1$ everywhere. This sharpness applies
only to the absolute bound, with no prescribed alignment.
If for every $N$ one of the four words starts at some $j≥N$, both values
are irrational. No positive frequency is needed. Index zero is prime 3.

The [signed test](external/CrossBaseFour.lean) needs just $d_i$ and
the triple at $2i≥t$ when its outer bits differ. The middle bit must
equal $d_i$ for the difference and differ for the sum. At $i=2$ the
triple is 001 from 13, 17 and 19, while $d_2=1$ from 7. This excludes
the difference at $t≤4$.

[Maynard, Theorem 3.3, p. 3](https://arxiv.org/pdf/1405.2593v2#page=3)
counts constant runs without a condition linking indices $i$ and $2i$.
[Lau, Theorem 1.5, p. 4](https://arxiv.org/pdf/2409.12819v2#page=4)
selects among patterns for squarefree moduli, excluding modulus four.
The [Lemke Oliver–Soundararajan Main Conjecture, p. 2](https://arxiv.org/pdf/1603.03720v4#page=2)
predicts combined frequency $4/2^7=1/32$. Neither the word recurrence
nor the signed violations follow from the checked theorems.

The [certified prefix test](CrossBaseLocalPrefix.lean) uses $d_{6141}=1$
and 00011 at 12282, giving $c_{6141}=2$ for the sum. For the difference
$d_{6142}=0$ and 0111 at 12284 force $c_{6142}<0$ regardless of the
unread next bit. Hence $t≥12283$ and $t≥12285$ respectively for all odd $Q$.

### Base-four periods dividing twice an odd number

Let $L$ be odd, $Q>0$ divide $4^{2L}-1$, $t≥0$ and $A$ be any integer.
If either $3ρ+F(1/4)$ or $3ρ-F(1/4)$ is $A/(2^t Q)$, then **$Q$ divides $15A$**.
Thus a reduced odd denominator of 45 is impossible, since $45$ divides $4^6-1$.
In this example $45∣15A$ means $3∣A$, so any surviving fraction can be
written over $15·2^t$. An even numerator permits further cancellation
of powers of two. The reduced odd denominators 65 and 91 are also
impossible. The factor 15 cannot be discarded by this argument.
[General theorem](CrossBaseHalfPeriod.lean) ·
[Original primes and the 45 example](external/CrossBaseHalfPeriod.lean)

Choose an index modulus $D$ divisible by $4L$ so that the rational offset has a
fixed phase $c$ after removing any positive multiple of $D$ binary digits.
As in the coprime-grid argument, the finite set $S$ of two-sided binary limits
on the grid of denominator $2^{2L}-1$ includes zero. Every state has a strictly
interior predecessor on this same grid. Write $U$ for all such predecessors.
An edge from $u$ to $x$ satisfies $3x≡c+sY(u)$ modulo one, with $s=±1$ and
$Y(u)$ the base-four reading of the binary digits of $u$.

For $u,v$ in $U$, subtract the two edge equations. Since $2^{2L}=4^L$,
$(4^L-1)(Y(u)-Y(v))$ is integral. At every shift the signed sparse difference
belongs to $[-1/3,1/3]$. The shifts by zero and $L$ therefore agree as real
numbers. Applying the digit recursion repeatedly shows that the **signed digit
differences** have period $L$, since an integer of absolute value at most $2/3$
is zero. Reading these same differences in binary puts $u-v$ on the grid of
denominator $2^L-1$. This works for negative differences and permits either
word to have a larger period. [Signed period lemma](CrossBaseSignedPeriod.lean)

Since $L$ is odd, multiplication by three is injective modulo one on $U$.
Choosing one predecessor in $U$ for each element of $U$ therefore gives a
permutation of $U$. In particular a predecessor $v$ of zero must also point
to some $x$ in $U$. Then $3x$ is integral, so $x$ is $1/3$ or $2/3$ and has
alternating digits. The digits of $x$ at $j$ and $j+L$ are opposite. A common
signed difference from those two digits must be zero. Applying this to the
pair $x,v$ gives $v=x$. Its sparse reading is $1/15$ or $4/15$, forcing $15c$
integral. Combining this with $(2^D-1)2^t r$ integral for $r=A/(2^tQ)$ gives
$15·2^t r$ integral. The previous numerator test at denominator 15 applies
to the resulting integer.

### Base-four periods dividing four times an odd number

**The same conclusion $Q∣15A$ holds for $Q∣4^{4L}-1$ and odd $L$.**
For example $4^4-1=255=15·17$, so $A/(255·2^t)$ requires $17∣A$.
The [eightfold period test](#base-four-periods-dividing-eight-times-an-odd-number)
strengthens this restriction. [General theorem](CrossBaseQuarterPeriod.lean) ·
[Original primes](external/CrossBaseQuarterPeriod.lean)

Fix the phase as before and take four successive interior predecessors
$x_1,x_2,x_3,x_4$ of $x_0=0$. Each has period $4L$ and satisfies
$3x_{i-1}≡c+sY(x_i)$ modulo one. The signed period argument puts
$x_1-x_2$ on the binary grid of period $2L$ and $x_2-x_3$ on that of
period $L$. Thus $Y(x_3)-Y(x_4)$ is also on the latter grid.

Every signed sparse difference on this last grid vanishes. Let $f_i$
be the difference at shift $i$ and put $h=(L+1)/2$. Multiplication by
$4^h=2·2^L$ acts as doubling modulo one on the grid, so
$2f_i-f_{i+h}$ is integral. Its absolute value is at most one, with
equality requiring $|f_i|=1/3$. The odd period excludes thirds. Thus
$f_{i+h}=2f_i$ exactly, and boundedness forces $f_0=0$.
Consequently $3(x_2-x_3)$ is integral, and the same coprimality yields
$x_2=x_3$. [Odd grid lemma](CrossBaseOddDifference.lean)

Now put $u=x_1$, $v=x_2$, using the same letters for their periodic words.
The identities reduce to

$$
3X(u)≡3X(v)≡s(Y(v)-Y(u))\pmod 1.
$$

If $u=v$, then $3X(u)$ is integral, so $u$ alternates and the conclusion
follows. Suppose they differ. Interchanging them and reversing $s$ if
necessary puts $X(v)-X(u)≡1/3$ modulo one. Let $e_i=i\bmod2$ and let
$r_i$ be one when $X_i(v)<X_i(u)$, zero otherwise. Doubling gives

$$
3(X_i(v)-X_i(u))=1+e_i-3r_i,\qquad
v_i-u_i=e_i-2r_i+r_{i+1}.
$$

The fractional part of $Y_i(v)-Y_i(u)$ therefore has first two binary
digits $r_i,e_i$. In fact the signed sparse difference has the same sign
as the binary difference. Adding $r_i$ to it gives a number strictly
between zero and one. Multiplication by four leaves the corresponding
fraction at the next shift after subtracting $2r_i+e_i$. Reversing the
sign complements both bits. Write the resulting pair as $b_i,p_i$.
[Wrap digits](CrossBaseThirdWrap.lean) · [Division equations](CrossBaseThirdDivision.lean)

Put $K_n=⌊3X_n(u)⌋$, taking values in $\{0,1,2\}$. Dividing the
interleaved digits by three gives $K_{2i+1}≡2K_{2i}+b_i$ and
$K_{2i+2}≡2K_{2i+1}+p_i$ modulo three. Let $z_i=[r_i≠e_i]$ and
let $D_i$ be $K_{2i}$ when $p_i=0$, or $1-K_{2i}$ modulo three
otherwise. Since $r_n=1$ exactly when $K_n≥2-e_n$, the twelve
possibilities for $(K_{2i},b_i,p_i)$ give

$$
D_{i+1}=(1-D_i+z_i)\bmod3,\qquad
z_{2i}=[D_i=2],\qquad z_{2i+1}=[D_i=z_i]=[D_{i+1}=1].
$$

These three rules admit no periodic solution. For $i>0$ the pair
$z_{2i-1},z_{2i}$ determines $D_i$. An even period $2P$ of $z$
therefore gives period $P$ for $D$ away from index zero. The first
rule gives period $P$ for $z$ there, hence everywhere by periodicity.
An odd period is impossible too. Each of the three initial states forces
$D_2=1,z_2=0,z_3=1$ and then $z_4z_5z_6z_7=0000$. Four zeros
starting at any odd position would force two consecutive states equal
to zero, contrary to the first rule. This rules out the distinct pair.
[No-period proof](CrossBaseThirdMachine.lean) ·
[Collision theorem](CrossBaseThirdCollision.lean)

For period $2^aL$ with $a≥3$, the same signed difference descent leads
to a fixed word $x_a=x_{a+1}$. The previous word $x_{a-1}$ may differ
from it by a third modulo one. The fixed relation now involves
$Y(x_a)-Y(x_1)$, whereas the wrap digits involve $Y(x_a)-Y(x_{a-1})$.
The three-state calculation requires these to be the same pair. Comparing
$x_a$ and $x_{a-2}$ instead gives
$3(x_a-x_{a-2})≡s(Y(x_a)-Y(x_{a-1}))$ modulo one. The two digit
differences share $x_a$ and cannot have opposite nonzero signs at
the same index. These conditions alone are insufficient. For $s=1$
take the repeated words $v=1010$, $u=0101$, $w=1001$ in the roles
of $x_a,x_{a-1},x_{a-2}$. Then $X(v)-X(u)=1/3$ and
$3(X(v)-X(w))=1/5=Y(v)-Y(u)$. But $3X(v)=2$ while
$Y(v)-Y(w)=3/255$, so the relation with $x_1=w$ fails.

### Base-four periods dividing eight times an odd number

For $a=3$ the [coupled division proof](cross-base-eighth.md) enforces
both relations simultaneously. For either sign the [prime theorem](external/CrossBaseEighthPeriod.lean)
gives $Q∣15A$ when $Q∣4^{8L}-1$ and $L$ is odd. At $Q=65535=15·4369$
this forces $4369∣A$. Together with the grid exclusions at 1, 3 and 5,
a reduced odd denominator must be 15 or have the multiplicative order
of four divisible by sixteen.

For any $P=2^a L$ with $L$ odd, [all paths](CrossBaseDescent.lean)
on the same phase reach a common fixed reading by depth $a$. Two fixed-reading
equations alone are insufficient. At $P=16$ the binary numerators
$43946,39834,26470$ over $65535$ satisfy the first two equations with
$s=1$, but [no third predecessor](CrossBaseDescentExample.lean) is possible.

### Prime factors of a reduced denominator

Write $3ρ±F(1/4)=A/(2^tQ)$ with $Q$ odd and coprime to $A$.
For odd $L$ split $4^{2^aL}-1$ into $D_0=4^L-1$ and
$D_{i+1}=4^{2^iL}+1$ for $i<a$. Two positive layers are excluded by
the [quartet argument](external/CrossBaseQuartet.lean). One positive
layer with $D_0$ forces fifteenths by [mixed columns](external/CrossBaseColumn.lean).
Outside $Q=15$, [three distinct layers](external/CrossBaseLayers.lean)
therefore contribute prime factors of $Q$, with at least one prime $≥193$.

The [first sparse predecessor](CrossBaseOrbitPhase.lean) retains denominator $Q$.
For $Q=qR$ and $R∣4^n-1$, subtracting the sparse rotation by $n$ gives
a signed difference on the $q$-grid. If $Q∤4^n-1$ this difference is nonzero.
[All its rotations](external/CrossBaseOrbit.lean) must avoid the open middle third.
The test fails for $q=193$ and $449$, yielding
[$Q=15$ or $Q≥9615$](external/CrossBaseOrbitBound.lean).
For example $2895=3·5·193$ passes the three-layer condition at $L=3$,
but $R=15$ and $n=2$ exclude it.
An open test at $q=641$ is to require the same numerator $b$ to pass
the signed test for every multiple of $n$. The corresponding numerators
are $b(1+4^n+⋯+4^{(j-1)n})$ modulo $q$, allowing zero.

### Denominators five and fifteen

For Q=5, four has order two modulo five. The coprime-grid argument does not apply, but the sparse-coefficient orbit obstruction excludes every A/(5·2ᵗ), with arbitrary t ≥ 0, for both 3ρ + F(1/4) and 3ρ − F(1/4). On clearing denominators, the sparse coefficient has odd part five. [Denominator-five corollary](external/CrossBaseCoprimeGrid.lean)

At denominator 15·2ᵗ the sum can equal A/(15·2ᵗ) only if A is congruent to 2ᵗ or 4·2ᵗ modulo 15; the difference requires the negatives of these two classes. A two-sided zero limit in the aligned prime tails forces the sparse predecessor to be strictly interior and periodic with period two. Its only possible words are 01 and 10 repeated: their binary values are 1/3 and 2/3 and their base-four values are 1/15 and 4/15. [Signed numerator test](CrossBaseFifteenths.lean) · [Prime corollary](external/CrossBaseCoprimeGrid.lean)

A [run](CrossBaseSyncTargets.lean) at $n>0$ has period dividing two over
$l≥3$ digits, with $d_{n-1}≠d_{n+1}$. Under either fifteenths relation
the [start](external/CrossBaseSync.lean) is divisible by $2^k$ when
$l+3≥3·2^k$ and $n≥(t+2)2^k$. Thus length nine forces divisibility by four.
Two such runs beginning with the same pair have the same [preceding
block](external/CrossBaseRunContext.lean) of length $2^k$ if
$l+3≥6·2^k$ and both starts are at least $(t+2)2^{k+1}$.
The five-digit [window test](CrossBaseSyncWindow.lean) pulls a long run
back to an alternating run at half the starting index. For a fixed
source bit and phase, three output bits determine the preceding pair.
The known existence of long prime runs gives no violation of these tests.
The [prime-race lead](external/CrossBaseRace.lean) modulo three after $i$
odd primes also detects exactly when the triple at $2i≥t$ is constant.
The detecting residues for even and odd $i$ must differ.

Consider the sum phase c=1/15 at an even predecessor index n. All three targets 0, 1/3 and 2/3 have the same value of 3x modulo one. The alternating source 1/3 therefore has an arithmetic edge to each of them. At odd n the phase is 4/15 and the source is 2/3. The target index 2n is always even. Both side choices survive: the sum reverses the side and the difference at the negative phase preserves it. At zero the below-side real representative is one. These arithmetic edges describe admissible periodic limits, not a single digit stream realizing every edge. The alternating word itself gives 16/15 for the sum and 14/15 for the difference, but contains no two consecutive zeros.

No cycle through zero follows from this graph. Its forward images at the sum's even phase, starting from the all-zero word, are exactly 1/45, 16/45 and 31/45, all outside the compressed grid. The local prime-run theorem can exclude a forced macroscopic block with a fixed forbidden word; the finite graph does not place the forward trajectory in such a family. [Exact edges, zero images and periodic example](CrossBaseFifteenths.lean)

### Farey bounds from the prime prefix

For either $3ρ±F(1/4)=A/(2^tQ)$ with $Q>0$, [Lean](CrossBaseFarey.lean)
proves $2^tQ>2^{6140}$, $Q>2^{120}$ when $t≤12032$, and $t≥12281$
when $Q=15$. No parity or reduction is needed.
Read the [12,288 bits](PolynomialHeightPrimeInput.lean) as $P$ in base two
and the first 6144 of them as $Y$ in base four. With $C=3P±Y$, the
[scaled value](CrossBaseFareyInput.lean) $3·2^{12288}(3ρ±F(1/4))$
lies in $[3C-1,3C+10]$. After a shift by $e≥t$, the shifted value
$2^e(3ρ±F(1/4))$ still admits denominator $Q$.
The [certificates](CrossBaseFareyCertificate.lean) enclose this interval
divided by $3·2^{12288-e}$ strictly between neighboring fractions for
$e=0,12032$, testing the full denominator at zero. At $e=12280$ the
endpoint residues of $15[3C-1,3C+10]$ modulo 768 are 306 and 471
for the sum, 402 and 567 for the difference. Neither interval crosses
a multiple of 768.

### A finite prime certificate at denominator fifteen

For either signed relation let j be the start of the prime word 0010010. An occurrence forces the dyadic exponent t in A/(15·2ᵗ) to exceed j. One of the overlapping copies of 0010 starts at an even index i, either j or j+3. Its binary tail Xᵢ is between 1/8 and 3/16. If i ≥ t, clearing the dyadic denominator leaves the signed phase 1/15 or 4/15, and the sparse tail lies in [0,1/3]. The resulting signed adjustment puts 3Xᵢ strictly between two integers while the aligned relation requires it to be an integer after adjustment. At zero-based odd-prime index 134 the seven primes are 769, 773, 787, 797, 809, 811 and 821. Thus both original combinations exclude every A/(15·2ᵗ) with t ≤ 134. Recurrence of this particular word would exclude the entire family for both signs. There is also a shorter parity-sensitive test. If 0111 or 1000 begins at even index i, the fractional part of 3Xᵢ lies between 5/16 and 11/16, strictly within the forbidden interval (4/15,11/15). A single such occurrence gives t > i. Infinitely many odd-indexed starts of an actual constant run of length at least three would therefore exclude every fifteenths offset. It remains an open prime-pattern input. For the unique word at 43/30 the same calculation with t = 1 excludes every positive start, certifying non-normality. The proofs and the finite certificate are in `CrossBaseFifteenthsWord.lean` and `CrossBasePrimeWord.lean`. The actual-prime adapter is `External.three_mul_add_sub_digitSeries_fourth_ne_small_fifteenths`.

### What the escaping branches imply

Write a periodic source in an even number P of binary digits and let J = 4ᴾ − 1. The three lifts of its signed sparse image have numerators N + jJ modulo 3J, with j = 0, 1, 2. Multiplying by 4ᴾ = 1 + J sends the label j to j + N modulo 3 because 3 divides J. Whenever 3 does not divide N, the three lifts are rotations through 2P binary places. This gives a period of 6P for a lifted word. Minimality of that period requires a separate argument. The exact integer congruence and the counts at the thresholds 1/3, 1/2 and 2/3 are in `CrossBaseFifteenthsRotation.lean`.

**Every full period obtained from either constant seed has one more or one
fewer one than half its length.** The displayed lengths are $P_j=2·6^j$.
At the same time, for $j≥1$ each period read cyclically contains a constant
run of length at least $2^j$ and both alternating words of that length.
These are statements about periodic branches of a proposed relation.
They do not establish which branches occur in the prime digits or where
their blocks would start.

Here is the calculation. Let $e$ be the alternating word starting with
either bit. Its base-four value is $1/15$ or $4/15$. Let $w$ have even
period $P$ and write $E(w)=\sum_{i<P} w_i-P/2$. For a sign $s=±1$ set
$δ_i=s(w_i-e_i)$ and $T_i=s(Y_i(w)-Y_i(e))$, with $Y_i$ the base-four
tail starting at $i$. The next word $u$ satisfies $3X_0(u)≡T_0$ modulo
one, where $X_i$ is the binary tail. Put $B_i=[T_i<0]$.
If $3$ does not divide $E(w)$, then no $T_i$ is zero. Indeed $JT_i$ is
integral with residue $sE(w)$ modulo three, since every power of four is
one modulo three and each length-$P$ block of $e$ has $P/2$ ones.

The fractional part $T_i+B_i$ lies in $(0,1/3]$ or $[2/3,1)$, with leading
binary digit $B_i$. The next digit is $δ_i+2B_i-B_{i+1}$ by the base-four
recursion. Since $3X_{2i}(u)≡T_i$ modulo one, dividing this binary expansion
by three gives the two equations below, with $K_i=⌊3X_{2i}(u)⌋$ and
$L_i=⌊3X_{2i+1}(u)⌋$ in $\{0,1,2\}$. None of these tails is dyadic because
the nonzero fractional parts have odd denominators.

$$
2K_i+B_i=3u_{2i}+L_i,\qquad
2L_i+δ_i+2B_i-B_{i+1}=3u_{2i+1}+K_{i+1}.
$$

Modulo three the increment of $K_i+B_i$ is $δ_i$. Thus a shift by $P$
adds $sE(w)$ to $K$ and $2sE(w)$ to $L$ modulo three. Each triple of
rotations visits $0,1,2$ exactly once. The two equations show that $6P$
is a period of $u$. Summing them over $3P$ pairs, the endpoint terms
cancel and both carry sums are $3P$. The exact result is

$$
E(u)=sE(w)+2\sum_{i<P}B_i-P.
$$

For the zero seed $P=2$ the borrows are both one for $s=1$ and both
zero for $s=-1$, giving $E(u)=s$. The all-one seed gives $E(u)=-s$.
At every subsequent step there are exactly half as many borrows as
positions. To check this, comparison with the alternating sparse tail
agrees with binary comparison, since the first differing digit determines
both orders. At even positions compare $X_{2i}(u)$ with $(1+e_0)/3$ and
at odd positions compare $X_{2i+1}(u)$ with $(2-e_0)/3$. Across the three
rotations the respective counts below these thresholds are $1+e_0$ and
$2-e_0$. Equality cannot occur. Reversing the sign complements all borrows
and preserves their count. Thus $|E(u)|=1$ propagates through every
generation and every branch.

For the runs, consider $m$ consecutive matches to $e$. All $δ_i$ on the
segment vanish and $B_i$ is constant up to and including the next position.
Starting at the three rotations gives each possible initial $K_i$.
For borrow zero the three branches repeat the pairs 00, 01 and 10
respectively. For borrow one they repeat 01, 10 and 11. Each branch
keeps its initial $K_i$ throughout. The constant seed has a match of
length one to either phase. Hence both a match to the next phase and a
constant run double in length at each step. A constant segment of length
$2^j$ changes the excess of ones over zeros by $2^j$ in absolute value.
Taking prefixes through two displayed periods, at least one prefix has
absolute excess at least $2^{j-1}$. In particular these complete-period
identities cannot give a uniform logarithmic bound on prefix discrepancy.
The argument gives no such bound on the prime race.

Lean checks the [carry counts and run transport](CrossBaseEscape.lean),
the [real-tail recurrences](CrossBaseEscapeLift.lean), the [comparison
with both phases](CrossBaseEscapeSign.lean) and the
[induction from either seed](CrossBaseEscapeOrbit.lean).
The [orbit statement](CrossBaseEscapeOrbitTargets.lean) allows either
sign and either phase at each step. For every sequence of branch labels
$k_j∈\{0,1,2\}$ there is a chain with $3X_0(u)=\{T_0\}+k_j$ at each
step, where braces denote the fractional part. The [existence and prefix
theorems](CrossBaseEscapeCheck.lean) also check that some prefix of length
at most $4·6^j$ has at least $2^{j-1}$ absolute digit excess. The length
$2·6^j$ is a period, with no claim of minimality.

### A rational offset can determine the whole word

For arbitrary binary digits write X and Y for their values in bases two and four. Every x in [0, 8/3] occurs as 3X − Y. A digit can be chosen greedily because the two intervals allowed by the next digit overlap. In the residual scaled by 2ⁿ, the available interval is [0, 3 − 2⁻ⁿ/3]. Choose zero when the residual is at most 3/2 − 2⁻ⁿ/4 and one otherwise. The recursion keeps every residual bounded, so the unscaled remainder tends to zero. This construction places no restriction on the digit density or the occurrence of long constant words.

One surviving fifteenths offset admits an exact test. At 14/15 the only word for 3X − Y is 0101… . More generally, for either sign, equality with the value of either alternating word forces equality of every digit. After n matching digits the binary tails differ by at most 1/(9·2ⁿ), since sparse tails lie between zero and 1/3. A first disagreement with an alternating binary tail of 1/3 or 2/3 would give a difference of at least 1/6. Thus the greedy realization at 14/15 cannot give a counterexample with long constant runs. The declarations are `fullDifferenceInterval_proof`, `eq_alternating_of_signed_eq` and `difference_eq_fourteen_fifteenths_iff` in `CrossBaseSubsum.lean`.

### An overlap-free rational offset

The offset 43/30 has exactly one binary representation under 3X − Y. If two representations first disagree at digit j ≥ 1, multiply the common value by 4ʲ. Its contribution from the common prefix is an integer. Choosing one contributes a further integer 3·2ʲ − 1 and leaves a nonnegative tail. Choosing zero allows a remaining tail of at most 3·2ʲ − 1/3, attained by all ones. Thus the value on this scale lies between an integer and that integer plus 2/3. But 4·43/30 has fractional part 11/15, and multiplication by four alternates 11/15 and 14/15. Both exceed 2/3. The generic overlap exclusion and `uniqueFortyThreeThirtieths_proof` are in `CrossBaseSubsumUniqueness.lean`. The existence step uses the full subsum interval above.

Every representation of 43/30 is nonperiodic. More generally, suppose an eventually periodic word has a positive period H and minimal preperiod T for that H. Put D = 4ᴴ − 1. For T = 0 both readings have denominators dividing D. For T > 0, the adjacent digits at indices T−1 and T+H−1 differ. The numerator of 4ᵀDY is the sum of D times the length-T prefix and the next length-H block, both in base four. Its parity is the sum of those two differing digits, hence odd. The number 2ᵀDX is integral, so 4ᵀD·3X is even. Thus the reduced denominator of 3X − Y has dyadic exponent exactly 2T. The denominator 30 has dyadic exponent one. The declarations `existsUnique_nonperiodic_difference_eq_fortyThreeThirtieths` and `exists_nonperiodic_of_odd_dyadic_difference` are in `CrossBaseSubsumExample.lean`. The latter covers every rational in the subsum interval whose reduced denominator has odd dyadic exponent. Whether the word for 43/30 has positive limiting digit density or arbitrarily long constant runs remains open.

## A necessary residue for the start of a long run

Use zero-based prime-digit indices, beginning with the prime three. A recurrent run start in residue s modulo k means that arbitrarily late runs of arbitrarily large length begin at an index m ≡ s modulo k, and the digit immediately before m is opposite. Either digit may form the run. If B·X = r + C·Y with rational r, nonzero integer B and C, and sparse base 2ᵏ, then **s + v₂(C) ≡ v₂(B) modulo k**. Here v₂ counts the factors of two in the absolute value. Two distinct recurrent run-start residues would therefore exclude every such rational relation. For 3ρ ± F(1/4), one recurrent odd run-start class would suffice. The usual theorem giving long constant runs does not control the parity of their starting indices. The original unrestricted irrationality question remains open.

To check the residue by hand, write B = 2ᵘb and C = 2ᵛc with b and c odd. Pick a fixed h > u congruent to s modulo k, and move h digits back from each run start m. The new start m−h is aligned with a sparse tail. Shifting the rational relation far enough clears the power of two in the offset denominator. Multiplication by its remaining odd part Q leaves an integer difference between the two weighted tails. Now 2ʰ times the aligned binary tail, minus the error Xₘ − dₘ, is an odd integer. Indeed the last prefix digit is opposite dₘ, so their sum is one; all earlier prefix digits contribute even numbers. The absolute error is at most 2⁻ᴸ for a run of length L. Multiplying the integer difference by 2ʰ⁻ᵘ therefore places 2ʰ⁻ᵘ⁺ᵛQc times each sparse tail within a vanishing error of an odd integer. A convergent subsequence gives a genuine sparse word on that exact odd-numerator grid. A base-2ᵏ word using digits zero and one can have only a multiple of k as the exponent of two in a reduced rational denominator. Thus k divides h−u+v. This uses only one sequence of approaches and includes eventually constant sparse limit words.

The main declarations are `runStartResidueLaw_proof`, `ne_of_distinct_recurrentRunStart`, `primeRunStartIndependence_proof` and `irrational_three_mul_add_sub_digitSeries_fourth_of_odd_runStart` in `CrossBaseRunBoundary.lean`. The sparse-grid assertion is `sparse_dyadic_exponent_dvd_int` in `CrossBaseSparseValuation.lean`.

For readings in bases 2ᵃ and 2ᵇ, with a ≥ 1 and b ≥ 2, a run-start class s of the first stream must satisfy **as + v₂(C) ≡ v₂(B) modulo b**. The streams may be different. Repeat each digit of the first word a times, so its binary value is (2ᵃ−1) times its base-2ᵃ value and the run starts move from m to am. The multiplier is odd, which preserves both valuations. The two-stream binary residue theorem then gives the congruence. In particular, two classes whose multiples by a differ modulo b exclude every rational affine relation with nonzero coefficients. This covers all 1 ≤ a < b, including a = 2 and b = 3. The declarations `runStartResidueLaw_power_readings` and `ne_digitSeries_power_readings_of_distinct_recurrentRunStart` are in `CrossBasePowerReadings.lean`.

## Rational accumulation points and periodic boundaries

Suppose a rational x is an accumulation point of the actual normalized binary tails Xₖₙ₊ₛ as n tends to infinity. Let h ≥ 1 be the exponent of two in its reduced denominator. Then every relation B·X = r + C·Y of the preceding kind must satisfy **h+s+v₂(C) ≡ v₂(B) modulo k**. No bound comparing h with either coefficient is needed. Write x = A/(2ʰD) with A and D odd, and multiply the shifted relation through by its odd denominators. Removing s additional binary digits contributes a prefix integer times 2ʰ, which is even. The rational offset also makes an even contribution after replacing s by s+kT with T large. That replacement merely drops finitely many points from the progression. The remaining sparse reading is arbitrarily close to an odd-numerator grid, so some sparse word belongs to that grid exactly. Its dyadic denominator exponent is divisible by k.

Thus a single rational limit with h+s odd on the corresponding parity of the original prime digits would prove both 3ρ ± F(1/4) irrational. Two rational cluster points whose values of h+s differ modulo k exclude every nonzero pair of coefficients, even if the sparse word is independent of the dense one. The relevant declarations are `dyadic_exponent_of_rational_tail_cluster`, `irrational_three_mul_add_sub_of_rational_tail_cluster` and `ne_of_incompatible_rational_tail_clusters` in `CrossBaseRationalCluster.lean`. Known long prime runs supply the two endpoint limits 0 and 1, whose reduced denominators are odd; the even-denominator premise requires information about the beginnings of runs or other digit patterns.

Repeating each bit of any word exactly k times shows how restrictive the extra premise is. Its binary reading equals (2ᵏ−1) times the original word’s sparse reading, so every even-denominator rational cluster of the repeated word satisfies h+s ≡ 0 modulo k. This is `repeated_word_rational_cluster_phase`. The exact relation uses different streams for the two readings. Repeating the increasing-run stream preserves its mean and arbitrarily long runs while preventing a second cluster residue.

For a fixed periodic binary template, a genuine start is immediately preceded by the opposite of its terminal period digit. Assume arbitrarily late, arbitrarily long initial segments of that same template occur at starts m in class s modulo k. The binary limit one position before m has reduced denominator with exactly one factor of two. Indeed the template reading has numerator with the parity of the last template digit over the odd denominator 2ᴾ−1. Prepending the opposite bit makes the new numerator odd. The rational-cluster law then forces s+v₂(C) ≡ v₂(B) modulo k. Two such classes, even for different templates, exclude all mixed affine relations. An occurrence of one finite word, or a long copy without the preceding mismatch, does not establish that recurrence premise. In particular the available prime input has not established a second genuine start class. The explicit prime consequence is in `CrossBasePeriodicStarts.lean`.

## Reproduce the Lean checks locally

For the finite signed bounds alone, with the 4.36 project built, run

```sh
(
  set -eu
  ulimit -s 65520
  out=$(mktemp -d "$PWD/.lake/cross-farey.XXXXXX")
  trap 'rm -r -- "$out"' EXIT
  mkdir -p "$out/research"
  export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
  for m in PolynomialHeightPrefix PolynomialHeightPrimeInput CrossBaseRelations \
      CrossBaseFareyTargets CrossBaseFareyTest CrossBaseFareyInput \
      CrossBaseFareyCertificate CrossBaseFarey; do
    lean -j1 -DautoImplicit=false -R "$PWD" -o "$out/research/$m.olean" "research/$m.lean"
    "$(lean --print-prefix)/bin/leanchecker" -v "research.$m"
  done
)
```

To check the local criterion, alignment, race, four words and prefix with
the prepared Lean 4.33 prime adapter, run `bash research/check-cross-base-half.sh --local`.
For the period and denominator tests, run
`bash research/check-cross-base-half.sh`. This recompiles the period, factor, orbit and run
arguments and their prime adapters in a fresh output directory, checks the
axiom reports, and replays the adapters with the stock kernel checker.
The forty-fifths example is
`External.three_mul_add_sub_digitSeries_fourth_ne_forty_fifths`.

From the repository root, build the 4.36 project and then compile and kernel-replay the research modules in dependency order.

```sh
lake build
ulimit -s 65520
out="$PWD/.lake/scratch/cross-base-state-check"
mkdir -p "$out/research"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for m in CrossBaseRelations CrossBaseIrrationalityTargets CrossBaseGridPeriod \
    CrossBaseFiniteStates CrossBaseBilateral CrossBaseBilateralPhase \
    CrossBaseRationalPhase CrossBaseBilateralPredecessor CrossBaseBilateralCompression \
    CrossBaseSparseCoding CrossBaseIrrationality CrossBaseShiftedSlopes \
    CrossBaseDeepPredecessor CrossBaseTransientCoding CrossBasePowerSlopes \
    CrossBaseRunGrowthTargets CrossBaseBoundaryPrimes CrossBaseFullWidth \
    CrossBaseRepeatedDigits CrossBaseBoundarySlopes CrossBaseRunGrowth \
    CrossBaseOneSidedLift CrossBaseWideCoding CrossBaseWidePredecessor \
    CrossBaseCycleGrowth CrossBaseSparseDenominator CrossBaseWideCycle CrossBaseOddSlopes \
    CrossBaseMeanShifts CrossBaseSignedDyadic CrossBaseCoprimeTargets CrossBaseCoprimeGrid \
    CrossBaseHalfPeriodTargets CrossBaseSignedPeriod CrossBaseHalfPeriod \
    CrossBaseThirdTargets CrossBaseThirdMachine CrossBaseThirdWrap CrossBaseThirdDivision \
    CrossBaseThirdCollision CrossBaseOddDifference CrossBaseQuarterPeriod \
    CrossBaseDescentTargets CrossBaseDescent CrossBaseDescentExampleTargets CrossBaseDescentExample \
    CrossBaseOppositeTargets CrossBaseOpposite CrossBaseOppositeGrid \
    CrossBaseQuartetTargets CrossBaseQuartet CrossBaseQuartetWeights CrossBaseQuartetDifference \
    CrossBaseQuartetGrid CrossBaseColumnTargets CrossBaseColumnGridTargets CrossBaseColumnCollision \
    CrossBaseColumnSplit CrossBaseColumnPeriod CrossBaseColumnTransfer CrossBaseColumnPath \
    CrossBaseColumnStart CrossBaseColumnGrid CrossBaseLayerTargets CrossBaseLayers \
    CrossBaseLayerBound CrossBaseOrbitTargets CrossBaseOrbitExample CrossBaseOrbitPhase \
    CrossBaseOrbitFactor CrossBaseOrbitBoundTargets CrossBaseOrbitSieve CrossBaseOrbitBound \
    CrossBaseSyncTargets CrossBaseSyncWindow CrossBaseSyncTail CrossBaseSync \
    CrossBaseRunContextTargets CrossBaseRunContext CrossBaseRaceTargets CrossBaseRace \
    CrossBaseEighthTargets CrossBaseEighthMachine CrossBaseEighthCertificate \
    CrossBaseEighthCoverage CrossBaseEighthExclusion CrossBaseEighthDivision \
    CrossBaseEighthSource CrossBaseEighthFraction CrossBaseEighthCoupling \
    CrossBaseEighthRotation CrossBaseEighthCollision CrossBaseEighthPeriod \
    CrossBaseEscapeTargets CrossBaseEscapeRunTargets CrossBaseEscape \
    CrossBaseEscapeOrbitTargets CrossBaseEscapeLift CrossBaseEscapeSign CrossBaseEscapeOrbit \
    CrossBaseEscapeCheckTargets CrossBaseEscapeCheck \
    CrossBaseFifteenths CrossBaseFifteenthsWord CrossBasePrimeWord CrossBaseFifteenthsRotation CrossBaseSubsum CrossBaseSubsumUniqueness \
    CrossBaseSubsumPeriod CrossBaseSubsumExample CrossBaseRunBoundaryTargets \
    CrossBaseSparseValuation CrossBaseRunBoundary CrossBasePowerReadings CrossBaseRationalCluster \
    CrossBasePeriodicStarts CrossBaseLocalTargets CrossBaseLocalCarry CrossBaseLocalGrid \
    CrossBaseLocalConverse CrossBaseLocal CrossBaseLocalWord CrossBaseFourTargets \
    CrossBaseFour CrossBaseFourExample PolynomialHeightPrefix \
    PolynomialHeightPrimeInput CrossBaseLocalPrefixTargets CrossBaseLocalPrefix; do
  lean -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean" || exit 1
  "$(lean --print-prefix)/bin/leanchecker" -v "research.$m" || exit 1
done
```

In a separate shell with the prepared Lean 4.33 checkout, run `bash research/external/check-shiu.sh`. The declaration `RokickiConstant.External.crossBase_binaryBaseFourIrrationality` has no prime-run premises. The companion `irrational_sum_and_difference_digitSeries_inv_pow` states both signs for the real part of the generating series evaluated at every 2⁻ᵏ, k ≥ 2. Its base-four specialization is `irrational_sum_and_difference_digitSeries_fourth`. The unrestricted power-of-two slope is stated by `irrational_signed_power_mul_digitSeries_inv_pow`, including all negative v. The general signed dyadic declaration is `irrational_signed_dyadic_mul_digitSeries_inv_pow`; `crossBase_signedDyadicIrrationality` closes the integer-form target. The axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

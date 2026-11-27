# Relations between the original value and the same digits in a sparse base

Let F be the odd-prime digit series, ρ = F(1/2), k ≥ 2, b = 2ᵏ and y = F(1/b). We ask about relations between the individual **values**. Normalize a putative integer relation by writing

$$
 A+B\rho=2^v m y,\qquad A,B\in\mathbb Z,\quad B\ne0,\quad v\ge0,\quad m\text{ positive and odd}.
$$

Both values are already known to be irrational. Changing the sign of a relation allows the coefficient of y to be positive.

## A coefficient bound for actual prime digits

**Lean proves m ≥ 2ᵏ−1.** In particular, F(1/4) cannot equal A+Bρ with A and B both dyadic rationals. Clearing their power-of-two denominators would give m = 1. The same holds for every k ≥ 2. Rational linear independence of 1, ρ and F(1/4) remains open here. [Exact theorem](CrossBaseRelations.lean) · [Unconditional 4.33 proof](external/CrossBaseRelations.lean)

Here is the reason the size bound is independent of B. Pick an index i with i+v = kℓ. Write Xᵢ for the binary tail of ρ after i digits and Yℓ for the base-b tail of y after ℓ digits. Removing the integer prefixes from the proposed relation gives BXᵢ−mYℓ ∈ ℤ. Binary digits used in base b satisfy 0 ≤ Yℓ ≤ 1/(b−1). Both constant digits have arbitrarily long runs by the prime-run theorem. Any such run can be shortened by at most k digits to align its start with i+v divisible by k.

Suppose m < b−1. If B is positive, choose an aligned run of ones long enough that 0 < B(1−Xᵢ) < 1−m/(b−1). Then B(1−Xᵢ)+mYℓ is an integer strictly between zero and one. If B is negative use a run of zeros and the integer −BXᵢ+mYℓ. The strict binary endpoint bounds hold because both digits recur. Lean 4.36 checks this argument with the two prime-run hypotheses. The separate 4.33 adapter supplies them unconditionally from the locally checked bounded-span theorem. Run `bash research/external/check-shiu.sh` in the prepared environment.

## A stronger test using residues of the coefficient

Lean proves that a relation also forces a positive a < m for which **every** least nonnegative residue

$$
 r_j=(b^j a\bmod m)\quad\text{satisfies}\quad (b-1)r_j\le m.
$$

To derive this, take a sequence of aligned runs with lengths tending to infinity. Use ones for B > 0 and zeros for B < 0. In either case mYℓ approaches a positive integer from below, because the positive quantity B(1−Xᵢ) or −BXᵢ tends to zero and adding it to mYℓ gives an integer. The candidate integers lie in a bounded finite set, so one occurs along a subsequence. Its limit a satisfies 1 ≤ a ≤ m/(b−1) < m. For any fixed j, the first j sparse digits along a further subsequence give a single base-b prefix P. Then bʲYℓ = P+Yℓ₊ⱼ, and passing to the limit gives 0 ≤ bʲa−mP ≤ m/(b−1). This interval lies in [0,m), which identifies the integer as rⱼ. The further subsequence may depend on j; the value of a was fixed first. Since m is odd, b is invertible modulo m and all these residues are positive.

Consequently, if m divides 2ᵗ−1 then k divides t. Indeed, write t = kq+s with 0 ≤ s < k. For each j we have 2ˢrⱼ₊q ≡ rⱼ modulo m. If s > 0 then 2ˢrⱼ₊q ≤ 2ˢm/(b−1) < m. The congruence is therefore an equality of positive integers. It makes rⱼ₊q strictly smaller than rⱼ for every j, which is impossible. For k = 2 this excludes every odd m dividing a Mersenne number 2ᵗ−1 with odd t, however large m is. The full residue test excludes more coefficients. For m = 5 the only possible a is 1, and the next residue is 4, exceeding 5/3. For m = 3 the orbit 1,1,… passes the test. Passing gives a necessary condition only. The Lean proof uses the integer gap between successive candidates to check a finite prefix of the orbit to any requested precision. Since the same finite set of numerators is available at each precision, a single numerator works at every depth. The separately compiled 4.33 theorem proves the entire criterion for the actual prime digits. For the strongest test, first clear denominators and divide the coefficients of the relation by their common divisor. [Residue test, period obstruction and base-four example](external/CrossBaseRelations.lean)

## Which prime powers can occur?

For even k, if m is a positive power of an odd prime p, a relation forces **k = 2 and p = 3**. In base four this excludes every affine expression A+Bρ with rational coefficients whose denominators involve only two and a single odd prime other than three. In base sixteen it excludes such expressions for every odd prime. The dyadic case follows separately from the size bound. An expression with B = 0 is impossible by irrationality of the sparse-base value. [Lean statement](CrossBaseRelations.lean) · [Application to prime digits](external/CrossBaseRelations.lean)

Here is the extra obstruction. If m divides 2ᵗ+1, write t = kq+s with 0 ≤ s < k. The positive integer a+2ˢr_q is a multiple of m. Each of a and r_q is at most m/(2ᵏ−1), so 2ᵏ−1 ≤ 1+2ˢ. Since s < k, this forces k = 2, s = 1, and equality throughout. In particular m = 3a.

For m = pᵉ, the least positive doubling period T is even because k divides T. Write x = 2^(T/2). Then m divides (x−1)(x+1). The two factors differ by two, so an odd prime can divide at most one. Minimality of T rules out m dividing x−1. Thus m divides x+1 and the preceding argument gives 3 dividing pᵉ. Powers of three really do pass the necessary base-four test, witnessed by a = m/3. Whether any gives an actual relation is open. For composite m with several prime factors a next test is whether the half-periods give minus one simultaneously on the denominator of a/m in lowest terms.

## Can a relation force a short prime run to grow?

There is a second obstruction on paper, now applied to the coefficient of ρ. Suppose B = +2ᵘ. For **every** positive m the proposed relation would turn a sufficiently long zero run into zero runs occupying a fixed positive fraction of their starting indices. Prime residues have density one half, which precludes this. For B = −2ᵘ the same conclusion follows if 2ᵏ−1 divides m. These two deductions have [staged Lean statements](CrossBaseRunGrowthTargets.lean).

Write Xᵢ for the binary tail, Yₙ for the base-b tail, b = 2ᵏ. For n large enough to make kn−v nonnegative, removing the integer prefixes gives X_{kn+u−v} = {±mYₙ}. On a zero run of length L beginning at n, one has 0 < Yₙ < b⁻ᴸ/(b−1). On a one run, 0 < 1/(b−1)−Yₙ < b⁻ᴸ/(b−1). Strictness follows from recurrence of both digits. Choose an integer c ≥ 0 with 2ᶜ > m/(b−1). A zero run therefore generates a run of at least kL−c bits starting at kn+u−v. Its digit is zero for the positive sign and one for the negative sign. With the negative sign and (b−1) dividing m, a one run generates a zero run of the same guaranteed length, since m/(b−1) is integral.

To iterate without losing the initial run, put h = u−v and choose an integer D ≥ 1 with (k−1)D ≥ |h|+c. Start from a zero run covering [j−D,j+1+D) with j−D ≥ v, available from arbitrarily long runs. If [s−D,t+D) is constant, its generated interval starts at k(s−D)+h and ends no earlier than k(t+D)+h−c, so it contains [ks−D,kt+D). Induction gives a constant block on [jkᵉ,(j+1)kᵉ) for all e. For fixed j > 0 the density of ones on these blocks tends to one half, by subtracting the two prefix counts. Consequently even alternating the two digits between successive blocks cannot satisfy the density theorem. This also excludes a negative power-of-two coefficient when k = 2 and m is a power of three, the family which passes the earlier modular test.

### Periodic words and rational offsets

The same growth argument on paper excludes both signs for a new family of rational offsets. Fix T ≥ 1, write D = 2ᵀ−1 and J = (bᵀ−1)/D with b = 2ᵏ. For m a positive multiple of J, u,v ≥ 0 and either sign, the number 2ᵘρ ± m2ᵛF(2⁻ᵏ) cannot be a rational whose reduced odd denominator divides D. The odd-T proof uses density and the initial zero run. The even-T proof also uses a local prime-run estimate.

To see this, absorb a power of two from the proposed rational denominator into u and v, so that the offset has denominator dividing D. After shifting by kn−v, the offset modulo one stays on the grid with denominator D. A block of L digits matching a T-periodic binary word determines the sparse tail to within b⁻ᴸ/(b−1) of P/(bᵀ−1), where P is the integer formed by one period in base b. Multiplication by m sends every such periodic value onto the grid with denominator D. The shifted binary tail is consequently within m b⁻ᴸ/(b−1) of this same grid modulo one. Each nonintegral grid point is at distance at least 1/(D2ᴹ) from every binary cell boundary of depth M. At the integral grid point either side gives a constant word. Choosing M = kL−c with 2ᶜ > Dm/(b−1) thus gives M digits of a new T-periodic word. The padded-interval induction above applies, starting with a sufficiently long zero run.

When T is odd every possible period has a proportion of ones differing from one half by at least 1/(2T), contradicting density on the magnified intervals. For even T use Maynard's Theorem 3.4 with a fixed admissible tuple and the CRT construction in the approximation note. For each fixed T it puts a run of T zero digits in every sufficiently large prime interval of length x^(7/12+ε), for a fixed 0 < ε < 5/12 (with a constant-factor enlargement). The prime number theorem places such an interval inside the primes indexed by [jkᵉ,(j+1)kᵉ) for all large e. A T-periodic word containing T consecutive zeros is identically zero, whereas the density on these same index intervals tends to one half. [Maynard, Theorem 3.4](https://arxiv.org/pdf/1405.2593) · [Fixed tuple, consecutive primes and interval length](transcendence.md)

For k = T = 2 the grid is {0,1/3,2/3} modulo one and J = 5. For example the odd coefficient 85 passes the older modular test using the cycle 7,28,27,23 modulo 85. The periodic-word argument excludes a relation 2ᵘρ ± 85·2ᵛF(1/4) = a/q whenever the odd part of q divides three. Formalizing the local prime-run input and this periodic-word deduction remains open in the project. [Exact signed offset targets](PeriodicRunGrowthTargets.lean)

## A complexity test for rational independence

Let P(L) be the number of distinct binary words of length L occurring in the digits of ρ. On paper a rational relation would force **polynomial** growth of P(L). For any two reals x,z in (0,1) with qx = az+c, q,a,c integers and qa ≠ 0, their shifted binary tails satisfy qXᵢ−aZᵢ ∈ ℤ. There are at most |q|+|a|+1 possible integers. Given a length-L block of z, the possible Zᵢ lie in a dyadic interval of length 2⁻ᴸ. For each integer the corresponding interval for Xᵢ has length |a/q|2⁻ᴸ and meets at most ⌈|a/q|⌉+2 dyadic cells of that length. Thus Pₓ(L) ≤ C P_z(L) with C independent of L. Apply this to x = ρ and z = y. The binary expansion of y inserts k−1 zeros before each digit of ρ. A block is determined by its starting position modulo k and at most ⌈L/k⌉ successive digits of ρ. Hence P(L) ≤ Ck P(⌈L/k⌉). Iterating at powers of k and using monotonicity gives a polynomial upper bound. Superpolynomial word complexity would therefore imply rational independence of the three values, in particular under binary normality. The current unconditional lower bound P(L)−2L → ∞ allows polynomial growth. The conditional complexity argument awaits Lean verification. [Proved lower bound](external/BlockComplexity.lean)

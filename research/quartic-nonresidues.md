# Joint least quadratic and quartic nonresidues

Use the same primes P throughout: P ≡ 1 modulo 4 and 2 is a fourth power modulo P. Write T₄ for the least positive nonfourth power and T₂ for the least positive nonsquare. Both are odd primes below P. Indeed each proper subgroup misses a unit represented in [1,P), and a composite least exception would factor into smaller positive integers in the subgroup. Every fourth power is a square, so T₄ ≤ T₂.

### Splitting input

Eligibility means complete splitting in E = ℚ(i, ⁴√2), apart from the ramified prime 2. For distinct odd primes q₁,…,qₙ, adjoining their fourth roots to E gives relative Galois group (ℤ/4)ⁿ. At each prime above qⱼ, the valuation of qⱼ is one (E is unramified there), while the other qᵢ have valuation zero. Thus any product of powers that is a fourth power in E has all exponents divisible by four. Kummer duality supplies the group. Conjugation in the full splitting field either preserves all exponent coordinates or negates all of them, since it acts on i by the same sign in every coordinate. Relative to eligible rational primes, Chebotarev therefore gives independent statuses fourth, square only, and nonsquare with probabilities 1/4, 1/4 and 1/2. The excluded primes dividing the finite radicands have zero density. The portable Lean 4.36 proof takes the finite splitting law as input. On the prepared 4.33 pin, complete splitting for positive intersections and finite inclusion–exclusion prove it unconditionally. [Closed splitting theorem](external/QuarticSplittingLaw.lean) · [Kummer duality, Theorem 5.28](https://www.jmilne.org/math/CourseNotes/FT421.pdf) · [Chebotarev and natural density](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf)

Elliott studied least power nonresidues over prime moduli. His corrigendum restricts the use of the prime 2 in the auxiliary-prime argument. The conditioning above puts its fourth root in the base field before testing any odd primes. [Elliott (1967)](https://doi.org/10.4064/aa-13-2-131-149) · [Corrigendum (1968)](https://doi.org/10.4064/aa-14-4-437)

### Densities on the eligible population

Index odd primes by t ≥ 0, starting at 3, and write dₜ = 1 when the t-th odd prime is 3 modulo 4. At rank t the quadratic failure has mass 2⁻⁽ᵗ⁺¹⁾, the quartic failure has mass (3/4)4⁻ᵗ, and a simultaneous first failure has mass (1/2)4⁻ᵗ. These follow by testing each preceding prime for squareness, fourth power, or fourth power respectively, and testing the final prime for nonsquareness, nonfourth power, or nonsquareness. For any set of ranks the finite partial sums approximate the event with error at most the density of surviving the first N tests. These bounds are 2⁻ᴺ for quadratic failure and 4⁻ᴺ for quartic or simultaneous first failure. Lean proves the infinite union for any chosen set of ranks for both simultaneous and quadratic failures, the simultaneous mass 2/3, the complementary mass 1/3, and the resulting conditional ratio. [Coincidence and tail estimate](QuarticInfiniteEvents.lean) · [Quadratic union and subtraction](QuarticQuadratic.lean)

With F(z) = Σ dₜ zᵗ⁺¹, the class-three probabilities for T₂, T₄, and simultaneous first failure are ρ, 3F(1/4), and 2F(1/4). Subtraction gives probability ρ−2F(1/4) for T₄<T₂ with T₂ ≡ 3 modulo 4. Conditioning again on T₄<T₂ gives 3(ρ−2F(1/4)). On the prepared 4.33 pin Lean identifies the genuine least-value conditional density with this number unconditionally. The signed-dyadic theorem proves its irrationality. [Conditional density](QuarticBias.lean) [Cross-base theorem](external/CrossBaseIrrationality.lean)

The first 24 odd primes enclose that last probability between 68053505983247/140737488355328 and 4253345696817/8796093022208, both below 1/2. The unconditional-on-order quadratic probability on the same eligible population exceeds 2937691/4194304, above 1/2. The interval calculation sums the matching digits exactly and bounds each remaining geometric tail by the entire unused mass.

Run `python3 research/check-quartic-nonresidues.py --limit 1000000 --prefix 24`. Among 9769 eligible primes, 6836 have T₂ ≡ 3 modulo 4. Among the 3234 with T₄<T₂, 1554 have that residue. A separate direct-power oracle below 200 gives (P,T₄,T₂) = (73,3,5), (89,3,3), (113,3,3). [Census and interval arithmetic](check-quartic-nonresidues.py)


### Formal arithmetic bridge

Lean 4.36 derives the finite splitting law from the densities of *positive* intersections, in which each coordinate imposes no power condition, a square, or a fourth power. A square-only condition is the difference of a square and a fourth power. A nonsquare condition is the difference of a unit and a square. Applying those differences coordinate by coordinate keeps the finite unit exceptions explicit. [Proof](QuarticPositivePatterns.lean)

For the degree calculation start over ℚ(i), including 2 as the first fourth-root radicand. A positive rational with a fourth root in ℚ(i) has a rational fourth root. Indeed if z⁴ is positive then z² is real (a purely imaginary square root would have negative square), so z is real or purely imaginary. Prime factorization then shows that z⁴ = ∏ pᵢ^eᵢ implies four divides every eᵢ. This includes the ramified prime 2. The kernel lemma has independent replay on 4.36 and 4.33. On the prepared 4.33 pin the Kummer correspondence gives the exact degree 4^f·2^s over ℚ(i) of the field for the subgroup generated by f full prime classes and s squares of other prime classes. The complete-splitting count for a finite Galois number field L over ℚ is asymptotic to X/([L:ℚ] log X), also replayed on 4.33. Each headline uses the three standard axioms. [Gaussian kernel](QuarticRadicalIndependence.lean) · [Kummer degree](external/QuarticMixedDegree.lean) · [Offline replay from the prepared checkout](external/check-quartic.py)

For disjoint sets of f odd fourth-root radicands and s odd square-root radicands the splitting field of the integral polynomial has absolute degree 8·4ᶠ·2ˢ. The factor 8 belongs to eligibility. Outside the finite ramification and root-collision sets, complete splitting is equivalent to simultaneous positive residue tests. Dividing the resulting prime density by 1/8 gives the positive intersection probabilities. The generic polynomial comparison adapts the licensed Erdős 980 proof and preserves its attribution. [Polynomial comparison](external/IntegralPolynomialSplitting.lean) · [Absolute field degree](external/QuarticPolynomialDegree.lean) · [Natural prime densities](external/QuarticSplittingLaw.lean)

The closed declaration `leastValues_bias_reversal` counts actual prime moduli below X using the published formal function `Erdos980.leastKthPowerNonresidue` at both exponents. Its denominator for the strict event counts precisely the eligible moduli where T₄<T₂. The theorem `leastValues_distinct` gives their relative density 1/3. Running `python3 research/external/check-quartic.py` on the prepared environment rebuilds the external number-field inputs offline and replays the headline. [Genuine least-value theorems](external/QuarticLeastValues.lean)

For a hand interpretation, conditional on distinct failures, the first quartic failure has its original geometric rank distribution. At that failure the prime is a square only. Subsequent odd primes still have independent quadratic tests, so the probability of a class-three nonsquare starting at the next prime is the corresponding binary tail of the original digit stream. Averaging that tail over the geometric rank gives the same number. [Real bias formula and other radices](CrossBaseBiasLimit.lean)

### Radix eight and higher

At b = 2ᵏ with k ≥ 3 the base field K = ℚ(ζ_b) contains √2 = ζ₈ + ζ₈⁻¹. It cannot contain a fourth root of 2. Indeed K contains all fourth roots of unity, and its abelian Galois group makes every intermediate field Galois over ℚ. The real field ℚ(⁴√2) omits the nonreal conjugates of its generator, whose polynomial X⁴−2 is Eisenstein. Thus the class of 2 in Kˣ/(Kˣ)ᵇ has exact order b/2. Its b/2-th power is a b-th power via √2, and a b-th root of 2^(b/4) would give ⁴√2 in K after multiplication by a b-th root of unity. Consequently the eligible splitting field has absolute degree (b/2)². At radix eight the actual prime density is 1/16. Lean proves the fourth-root exclusion for every abelian Galois extension of ℚ, the order-four class, the degree of the radical field, and the prime-density limit without analytic hypotheses on the prepared 4.33 pin. [Abelian descent](DyadicTwoKernel.lean) · [Absolute degree](external/OcticEligibleDegree.lean) · [Eligible primes](external/OcticEligibility.lean)

For each fresh odd prime the cyclotomic base is unramified at that prime. Its valuation isolates its exponent in any mixed relation, leaving only the class of 2. Kummer theory then gives one factor 2ʲ for each fresh 2ʲ-power test. The finite positive density in the [staged octic and higher-radix target](DyadicSplittingTargets.lean) uses *all* primes in the denominator. Conditioning on eligibility cancels the factor (b/2)². The [finite positive-test theorem](external/DyadicPositiveSplitting.lean) proves the absolute density for every fixed k ≥ 3 on Lean 4.33. [The least-value family](external/DyadicLeastValueFamily.lean) also includes the separate quartic normalization. The octic baseline has independent 4.33 replay. At P < 1,000,000 a separate computation counts 4924 eligible primes; 2445, 1226 and 606 pass the square, fourth-power and eighth-power tests on 3.

### The least eighth-power nonresidue

For prime moduli $P\equiv1\pmod 8$ where 2 is an eighth power, let $T_8$
and $T_2$ denote the genuine least eighth-power nonresidue and least nonsquare.
The eligible population has absolute density $1/16$. Within it the event
$T_2\equiv3\pmod4$ has density ρ, and $T_8<T_2$ has density $3/7$.
Conditioning on this strict inequality gives
$D_8=\tfrac73(\rho-4F(1/8))$. The first 24 odd primes certify
$0.4470874<D_8<0.4470876$ and $0.4835492<D_4<0.4835495$.
The quartic limit uses the eligible population for fourth powers. Both
population-specific limits are irrational.

Run `python3 research/check-quartic-nonresidues.py --octic` for the exact
rational endpoints and both counts below one million. Of 4,924 octic-eligible
primes, 3,472 had a class-three least nonsquare. Among the 2,096 with distinct
first failures, 953 had a class-three least nonsquare.
[Exact intervals](CrossBaseBias.lean) · [Closed octic theorem](external/OcticLeastValues.lean)
· [Eligible populations and limits](external/DyadicLeastValuesTargets.lean).

### Sixth powers and other even radices

At radix six the cyclotomic base is imaginary quadratic. Multiplying a sixth
root of a positive rational by a sixth root of unity puts it on the positive
real axis. The real elements of the base are rational. This gives the
eligible density 1/12 and independent sixth-power classes for the odd primes,
including 3. On this population the strict first-failure mass is
2/5 and the conditional class-three limit is
$D_6=5(\rho-3F(1/6))/2$. The signed dyadic irrationality theorem concerns
different evaluation points. Irrationality of this real expression needs a
separate argument.

More generally, for even b the same rotation puts a positive root in the
maximal real cyclotomic subfield. The field it generates over the rationals is
abelian, so every conjugate is real and is either the positive root or its
negative. Its square is therefore rational. This reduces the possible
positive-rational power-class correction to the quadratic subfields, whose
conductors may divide b.

On the prepared Lean 4.33 pin, the [sixth-power descent](SexticRadicals.lean)
also proves mixed independence in the canonical field, and
[the eligibility theorem](external/SexticEligibility.lean) gives the absolute
natural prime density 1/12. The finite local comparison excludes 2 and 3.
The command `python3 research/check-quartic-nonresidues.py --sextic` found
6,485 eligible primes below one million and a class-three least nonsquare for
1,197 of the 2,569 with distinct failures. [Joint-density target](external/SexticLeastValuesTargets.lean).

The closed sextic [positive splitting theorem](external/SexticPositiveSplitting.lean)
and [literal joint law](external/SexticLeastValues.lean) passed independent
4.33 stock-kernel replay at 9c2f930. For all exponents dividing six, the
absolute finite positive density is $1/(12\prod_i e_i)$, including tests
at the ramified rational prime 3 as a radicand. The exact 24-prime intervals
give $D_8<D_6<D_4$ and $0.4604596<D_6<0.4604598$.
[Bounds and irrationality equivalence](CrossBaseBias.lean).

The complete prepared 4.33 offline checks
`python3 research/external/check-quartic.py --dyadic` and
`python3 research/external/check-quartic.py --sextic` both exit zero.
The latter includes kernel replay of the literal least-value bias law.

### The ramified test at five for tenth powers

For a prime $P\equiv1\pmod {10}$ with 2 a tenth power, write $T_s$ for
the least positive integer outside the $s$th powers mod $P$. Five is
always square: quadratic reciprocity gives $(5/P)=(P/5)=1$.
Over $K=\mathbf Q(\zeta_5)=\mathbf Q(\zeta_{10})$, every rational
prime other than 5 has ramification index one, including 2. At 5 the
ramification index is four. Therefore a product of distinct rational
primes raised to exponents $a_q$ can be a tenth power in $K$ only if
$10\mid a_q$ for $q\ne5$ and $5\mid a_5$. These conditions suffice
because $\sqrt5\in K$ and $(\sqrt5)^{10}=5^5$. This rules out any mixed
relation between 2 and 5. For a primitive fifth root $w$, the element
$1+2w^2+2w^3$ squares to five by $1+w+w^2+w^3+w^4=0$. Lean verifies
both directions of the prime-exponent criterion.
[Exact cyclotomic kernel](TenthRadicalKernel.lean). Kummer theory gives the baseline degree
$[K:\mathbf Q]\cdot10=40$. With exponents $e_q\mid10$ at additional
odd primes the relative degree gains a factor $e_q$ for $q\ne5$ and
$e_5/\gcd(e_5,2)$ at 5. Complete splitting gives the reciprocal of this
degree as the prime density, after excluding the finitely many ramified
and tested moduli. The prepared 4.33 proof computes discriminant 125 and takes the rational
norm of the tenth-power relation. Its degree four forces divisibility
by five even at the ramified coordinate. In the residue field the square
root of five then reduces its test exponent from ten to five, or from two
to one. The resulting mixed degree and splitting counts are kernel-checked.
[Kummer correspondence, Theorem 5.30](https://www.jmilne.org/math/CourseNotes/FT.pdf) ·
[Complete-splitting theorem on the prepared pin](external/check-quartic.py) ·
[Field and splitting proof](external/TenthPositiveSplitting.lean).

Index the odd primes starting with $t=0$ at 3. For $s=2,10$, the mass
of passing the first $t$ tests at order $s$ and then failing the square
test is $1/2$ at 3, zero at 5, and $s^{-t}$ thereafter. Summing over
class-three ranks gives $sF(1/s)-1/2$. For $s=10$, summing over all ranks
gives $1/2+\sum_{t\ge2}10^{-t}=23/45$. Thus on the eligible population
the baseline class-three probability is $2\rho-1/2$, the strict event
$T_{10}<T_2$ has probability $22/45$, and conditional on that strict
event the class-three probability is $(45/11)(\rho-5F(1/10))$. The
24-prime enclosures put the baseline between 0.9008002 and 0.9008004
and the strict probability between 0.7973163 and 0.7973167. Both exceed
one half. The prepared 4.33 theorem closes the finite
splitting premise and proves the actual least-value law. [Closed headline](external/TenthLeastValuesClosed.lean) · [Literal density implication](external/TenthLeastValues.lean) ·
[Exact real enclosures](CrossBaseBias.lean).

The offline proof entry point is `python3 research/external/check-quartic.py --tenth`.

For $P<10^6$, 1,948 of 78,498 prime moduli are eligible. Among these
1,776 have class-three least nonsquare, 928 have distinct failures, and
756 satisfy both. The direct power-set oracle checks all eligible primes
below 2,000. Run
`python3 -B research/check-quartic-nonresidues.py --tenth --oracle-limit 2000`.


For radix twelve, the maximal real cyclotomic subfield
is $\mathbf Q(\sqrt3)$, so the first odd prime, 3, is already a square.
The [all-even theorem](even-square-laws.md) gives the class-three baseline
$2\rho-1$. The mixed rank calculation predicts strict-event mass $10/11$ and conditional class-three
probability $(11/5)(\rho-6F(1/12))$. The first exceptional rank differs
from the second-rank correction at ten. The mixed splitting law and its
consequences at twelve remain to be verified.

### The tied signs at three and seven

Take primes $P\equiv1\pmod{42}$ for which two is a 42nd power. Both
3 and 7 divide 42 and are 3 modulo 4. Reciprocity makes each a square
precisely when $P\equiv1\pmod4$. The two possible sign pairs each
have relative natural density $1/2$. This rules out a model assigning
independent signs to all odd primes in this population.

The splitting field $E$ of $(X^{42}-1)(X^{42}-2)$ acquires degree two
on adjoining $i$. A witness is $P=2143$, where $26^{42}=2$ modulo
$P$. Frobenius fixes every defining root after reduction. Two roots of
the same binomial coinciding after reduction must already be equal,
because the divided difference reduces to $42x^{41}\ne0$. Thus
Frobenius fixes $E$ but would negate $i$ after reduction. This local
calculation avoids any need to place 2143 outside an unspecified finite
exceptional set. Applying the complete-splitting asymptotic to each
field and taking the ratio proves the result. [Degree proof](external/FortyTwoDegree.lean) ·
[Relative natural densities](external/FortyTwoDensity.lean).

For a hand check, $213^{42}=2$ modulo 21169 realizes the opposite
sign pair. The direct enumeration below 22,000 finds the five primes
2143, 6679, 8191, 20959 and 21169. Below one million there are 131
eligible primes. In the order 3, 7, 5 the counts are 28 for +++,
34 for ++−, 33 for −−+ and 36 for −−−. These cutoffs are finite
checks. Run `python3 -I -B research/check-quartic-nonresidues.py --forty-two`
and, on the prepared Lean 4.33 pin,
`python3 -I -B research/external/check-quartic.py --forty-two`.

### All the other square signs

On that same population, take any finite set $S$ of odd primes excluding
7. Every assignment of square and nonsquare signs has relative natural
density $2^{-|S|}$. Retain the sign at 3 when a test at 7 is needed.
The statement counts zero as a square. For a fixed set, treating primes
dividing the product of the tests separately would affect only finitely
many moduli. [Independent square law](external/FortyTwoSigns.lean).

To see why, adjoin the square roots for the positive tests successively,
starting with 3 if it occurs. The prime 2143 already witnesses the first
doubling at 3. For each additional prime $q$, take a prime $p$ congruent
to 1 modulo 168 and modulo all earlier test primes, and congruent to a
nonzero nonsquare modulo $q$. Such primes exist by the Chinese remainder
theorem and Dirichlet’s theorem. Reciprocity makes $q$ a nonsquare
modulo $p$, while all earlier tests and 2 are squares.
[Witness construction](external/FortyTwoWitness.lean).

There is no reason to assume that 2 is a 42nd power at this auxiliary
prime. Instead let $p=42k+1$. At an integral root with $x^{42}=d$,
Frobenius sends $x$ to $xd^k$ after reduction. Its 21st power sends
$x$ to $xd^{(p-1)/2}$. Each earlier root has $d$ a nonzero square
modulo $p$, so the divided difference argument lifts this equality to
the field. For a square root of $q$ the value $d=q^{21}$ is a
nonsquare. Frobenius raised to 21 would negate the reduced root, proving
that adjoining this root doubles the degree. Complete splitting gives
the all-positive density. Subtracting successively gives all mixed
patterns. [Frobenius argument](external/FortyTwoFrobenius.lean) ·
[Field degrees](external/FortyTwoPatterns.lean).

Index the odd primes starting with $t=0$ for 3. The genuine least
nonsquare equals 3 with probability $1/2$ and 5 with probability $1/4$.
It can never equal 7. The mass is $2^{-t}$ for every $t\ge3$. The
fraction still unclassified after $n\ge3$ tests tends to $2^{1-n}$
for each fixed $n$, so the infinite sum follows by letting $n$ grow.
The class-three ranks among the first three are 0 and 2. Their
contribution to $2\rho$ is $1+1/4$, while only $1/2$ remains here.
Thus the class-three probability is exactly $2\rho-3/4$.
[Rank transfer](external/FortyTwoRanks.lean) ·
[Closed theorem](external/FortyTwoLeast.lean).

The first 32 odd primes and a geometric tail enclose the limiting
probability in $[698791475/1073741824,1397582951/2147483648]$.
Below one million the observed fraction is $86/131$. The least values
3, 5, 11, 13, 17, 19, 23 and 37 occur respectively 69, 34, 14, 7,
3, 1, 2 and 1 times. To reproduce the interval and counts together,
run `python3 -I -B research/check-quartic-nonresidues.py --forty-two --prefix 32`.

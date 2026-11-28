# How much of the prime sequence can a counterexample preserve?

Write p₀ = 2, p₁ = 3, … and S = ∑ₙ pₙ/2ⁿ⁺¹. The question about the actual primes is whether S is irrational. The following constructions test which properties of the primes could prove that assertion. The sequences constructed here consist of strictly increasing positive integers. Their terms can be composite. The constructions and their Lean status are recorded separately below. [Target statements](ErdosResidueTargets.lean)

## An exact example with sum four

Keep the initial two. Choose binary digits b₀,b₁,… for y = (4−S)/4, so y = ∑ⱼ bⱼ/2ʲ⁺¹. The certified enclosure for S puts y strictly between zero and one. Define

    x₀ = 2,      x₁₊ⱼ = p₁₊ⱼ + 4(b₀ + ⋯ + bⱼ).

Every consecutive gap equals the corresponding prime gap or that gap plus four. Thus the sequence is strictly increasing and has exactly the same residue modulo four as the corresponding prime at **every** position. In particular its odd terms encode the original Rokicki constant, digit for digit. The cumulative change to the nth term is at most 4n, so xₙ/pₙ tends to one by the prime number theorem.

The bit bⱼ contributes four to every xₙ from n = j+1 onward. Its total contribution to the weighted series is 4bⱼ/2ʲ⁺¹. Interchanging nonnegative sums gives ∑ₙ xₙ/2ⁿ⁺¹ = S + 4y = 4. The construction uses the real value S to specify the bits and works for either possible arithmetic nature of S.

For a hand check, Lean uses the certified 101-prime enclosure to prove that the first 30 digits of y are `000101001101001010100010000111` (the integer 87,337,095). The first fourteen replacement integers are 2, 3, 5, 7, 15, 17, 25, 27, 31, 41, 47, 53, 61, 63. The 15 replacing 11 leaves the modulo-four digit unchanged. [Certified interval for S](PrimeSeriesCertificate.lean)

More generally, fix M ≥ 1, preserve the first N primes exactly, and use increments M bⱼ from index N onward, with an arbitrary binary digit stream. Every term agrees with its prime modulo M. The additions to the full sum range over the entire closed interval [0, 2M·2⁻ᴺ], by the same geometric calculation. Lean 4.36 checks the full closed-interval construction, including N = 0 and both endpoints. For M = 4 and N = 1 the certificate combines it with S < 4 and explicitly proves equality of the replacement digit series with the repository’s original ρ. [General construction](../RokickiConstant/General/ErdosResidueCountermodel.lean) · [Unconditional sum-four theorem](PrimeSeriesCertificate.lean)

## Eventual agreement for every fixed modulus at once

Fix a modulus M ≥ 1 to preserve everywhere, a prefix length N, and any natural-valued allowance h(n) tending to infinity, however slowly. There is a nondegenerate interval of real values v for which one can choose a strictly increasing sequence x satisfying all the following conditions.

- Its first N terms are the actual primes and xₙ ≡ pₙ modulo M everywhere.
- Each displacement satisfies 0 ≤ xₙ−pₙ ≤ h(n).
- For **each fixed modulus** m, all sufficiently late terms satisfy xₙ ≡ pₙ modulo m.
- Its weighted sum converges to v.

Lean proves that for every real t some rational translate q+t is attained, since the interval has positive length. Taking t equal to 0, √2 or π gives a rational, a quadratic irrational or a transcendental value under the same displacement and congruence requirements. The eventual-agreement cutoff may depend on m. Consequently the prefix counts for any fixed residue word differ by a bounded amount. Its limiting frequency, when it exists, and the property of occurring infinitely often agree for both sequences. Exact agreement at every position for every modulus would determine each term uniquely. Taking h(n) ≤ √n and tending to infinity also preserves the prime number theorem's leading scale. For any originally given diverging allowance one may first replace it by its minimum with ⌊√n⌋.

**Packing the residue classes.** The proof uses successive moduli μₖ = M·k! and nondecreasing positive periods Qₖ with 2μₖ φ(Qₖ) ≤ Qₖ. Periods this dilute exist by the divergence of the sum of reciprocals of the primes and the inequality 1−1/p ≤ exp(−1/p).

Start beyond the prescribed prefix. At the start a of each block choose the largest stage k ≤ a such that Qₖ < a and 2Qₖ ≤ h(n) for every pₙ ≥ a. Begin sufficiently far out that stage zero qualifies. Each fixed stage eventually qualifies because h(n) tends to infinity. Take the next block start to be a+Qₖ. The periods never decrease, and the stage index tends to infinity. Each block [a,a+Qₖ) contains at most φ(Qₖ) primes, since each is greater than Qₖ and therefore coprime to it.

For the jth prime pₙ in this block, numbering from zero, let r be the unique integer in [0,μₖ) congruent to pₙ−(a+Qₖ) modulo μₖ. The two possible replacements are

    Lₙ = a + Qₖ + 2μₖj + r,      or      Lₙ + μₖ.

Both lie in [a+Qₖ,a+2Qₖ), have the required residue, and exceed the original prime by at most 2Qₖ. Both choices for one prime precede both choices for the next, within and across blocks. The displacement lies within h even if h fluctuates. The lower choices satisfy Lₙ ≤ 3pₙ, so their weighted series converges. Every fixed modulus m divides μₖ for k ≥ m, which gives the eventual agreement.

**Filling an interval.** Starting at the first modified index, the optional additions to the series have weights uₙ = Mₖ/2ⁿ⁺¹. Their sum is positive and finite. Since the Mₖ are nondecreasing, the sum of all weights after n is at least uₙ. Consequently their subset sums fill the whole interval from zero to their sum. Indeed, with residual target y in [0, uₙ + tail], skip uₙ if y ≤ tail and take uₙ otherwise. In either case the remaining target belongs to [0, tail]. Those tails tend to zero, which proves exact representation. Adding the convergent series of lower choices gives the claimed interval. Lean 4.36 proves the complete statement for the true prime sequence and an arbitrary diverging allowance. [Checked construction](../RokickiConstant/General/ErdosMultiscaleCountermodel.lean) · [Independent target](ErdosResidueTargets.lean)

**Why the size allowance matters.** If instead 0 ≤ xₙ−pₙ ≤ C for one fixed integer C and xₙ ≡ pₙ eventually modulo every fixed integer, choose modulus C+1. Eventually the only available displacement is zero. The two series then differ by a dyadic rational from finitely many initial terms. Lean checks the eventual-equality statement as `boundedRigidity_proof`. The distinction is between a constant allowance and an arbitrarily slowly diverging one. [Lean statement and rigidity proof](ErdosResidueTargets.lean)

## Finite-bit sections of a rational-sum witness

Take M = 4 and preserve at least the first prime exactly. Choose a rational weighted sum from the interval. For each fixed k the replacement sequence eventually agrees with the primes modulo 2ᵏ. Its k-bit section therefore differs from the actual prime section by a finite sum of integers divided by powers of two. For k ≥ 2 the actual section is irrational, so every one of those replacement sections is irrational too. Dominated convergence, using the convergent full series of nonnegative replacement terms, gives convergence of the sections to the chosen rational value. The same sequence works at every depth. Lean 4.36 checks the exact dyadic shift and convergence for any nonnegative integer sequence with a convergent weighted sum. With the actual prime-section input, the Lean 4.33 adapter proves the combined result unconditionally. In its statement the rational q and sequence x are chosen before the universal quantifier on k. Reproduce the axiom audit with `bash research/external/check-shiu.sh` in the prepared local environment. [Section identities](ErdosResidueTargets.lean) · [Closed theorem](external/ReplacementSections.lean)

A further question is how far divergence of the allowance can be weakened. Mere unboundedness cannot guarantee an interval. For example, let h(n) = n on powers of two and zero elsewhere. Through position 2ᵏ there are at most ∏ᵢ₌₀ᵏ(1+2ⁱ) possible displacement prefixes. After 2ᵏ, the remaining change to the sum is at most ∑ₙ≥₂ᵏ⁺¹ n/2ⁿ⁺¹ = (2ᵏ⁺¹+1)/2^(2ᵏ⁺¹). The number of prefixes grows at most as 2^((k+1)(k+2)/2), so the total length of these covering intervals tends to zero. Even before imposing congruences or strict increase, the attainable sums have measure zero. This covering argument is on paper. A further case to test is an allowance tending to infinity only on the even indices.

## How closely can these intervals approach the actual prime sum?

Lean verifies a quantitative bound on the whole interval. Replace the prescribed diverging allowance h(n) by min(h(n), n), which still tends to infinity. For every witness retaining the first N primes, the excess over S is then between zero and ∑ₙ≥N n/2ⁿ⁺¹ = (N+1)/2ᴺ. The whole nondegenerate interval from the construction lies inside [S, S+(N+1)/2ᴺ]. By taking a smaller closed interval inside its interior, one can put the entire interval strictly above S and arbitrarily close to it. One may also prescribe the first k bit sections exactly by choosing a modulus divisible by 2ᵏ and retaining the first term. The existence of a single interval with left endpoint exactly S remains open here.

For these witnesses xₙ/pₙ → 1, since xₙ ≤ pₙ+n and pₙ/n → ∞. Let mₖ count the terms strictly below 2ᵏ. Then mₖ ∼ π(2ᵏ) by the prime number theorem and monotonicity. The same argument at 2ᵏ⁺¹ gives mₖ₊₁/mₖ → 2. The first 2ᵏ removed from every term starting at mₖ contributes exactly 2^(k−mₖ) to the bit-section error once 2ᵏ exceeds the first term. Any further loss starts only at mₖ₊₁. Since xₙ = O((n+1)²), this further loss is O((mₖ₊₁+1)²·2^(−mₖ₊₁)), which is o(2^(k−mₖ)). Thus even a rational full sum permits irrational sections with this sharp truncation asymptotic. Here mₖ counts the replacement terms and can differ from π(2ᵏ). Lean checks both the asymptotic for the replacement and the comparison mₖ/π(2ᵏ) → 1. It also checks the corresponding asymptotic for the actual primes. [Replacement thresholds](ReplacementSectionThresholds.lean) · [Actual prime remainder](../RokickiConstant/General/CoordinateSize.lean)


## Prescribing the prime sections throughout an interval

Fix K and a prefix of N+1 primes. There is a closed interval of positive length strictly above S, within (N+2)/2ᴺ⁺¹ of S, such that **every** real v in it is the full sum of a sequence with all of the following properties.

* Its first N+1 terms equal the primes. Each term agrees with its prime modulo 2^max(2,K), and the two sequences eventually agree modulo each fixed modulus. Displacements are between zero and min(h(n),n), for any prescribed h tending to infinity.
* The sections through depth K equal the actual prime sections exactly. The number 1 and all sections from depth two on are jointly linearly independent over the rationals.
* The sections converge to v with error asymptotic to 2^(k−mₖ), where mₖ counts this sequence's terms strictly below 2ᵏ.

To see the independence, successive prime sections differ by a nonzero rational multiple of the next bit coordinate. This gives a triangular change of basis from 1 and the independent prime-bit coordinates to 1 and the prime sections. For the replacement sequence, eventual residue agreement changes each section by a dyadic rational. Such translations preserve independence in the presence of 1. At depths k ≤ K, the residue agreement holds at every term and the translation is zero. Choosing the modulus before constructing the interval ensures the same interval works for all v.

For example, prescribe the first eight sections. Both rational and transcendental sums occur even though the low eight bits of every replacement term are exactly the prime's low eight bits. Different v use different sequences. The statement leaves the actual prime sum's irrationality open. The 4.36 theorem states its independence input explicitly. The separately pinned 4.33 theorem discharges it. Run `bash research/external/check-shiu.sh` to reproduce the unconditional statement. [Prime-section independence](../RokickiConstant/General/ErdosSectionIndependence.lean) · [Interval theorem](PrescribedSections.lean) · [Closed theorem](external/PrescribedSections.lean)

## How large can the change in the sum be?

Assume pₙ ≤ xₙ ≤ pₙ+n and xₙ ≡ pₙ modulo D at every index, with D ≥ 1. At n < D the terms must agree. At any n, their greatest possible difference is uₙ = D⌊n/D⌋. Consequently the increase in the full sum is at most D/(2ᴰ−1). To calculate it, write uₙ as a sum of D over all positive j with jD ≤ n. Reversing two nonnegative sums gives D∑ⱼ≥₁ 2⁻ʲᴰ. For D = 2ᴷ this is a doubly exponential bound in the number of bits preserved at every term. For eight preserved bits it is 256/(2²⁵⁶−1).

Lean proves that this upper endpoint is the exact supremum even when eventual agreement modulo **every** fixed modulus is imposed. Given any number T of initial terms, start with the maximal displacements uₙ up to T, then hold the displacement constant at u_T. At a later prime gap strictly greater than u_T, drop the displacement to zero permanently. This preserves strict increase, every pointwise constraint and eventual equality to the primes. Such a gap always exists: for arbitrarily large L the integers L!+2 through L!+L are composite. The resulting sums approach the calculated upper bound as T increases. Equality would require every displacement to equal uₙ. Infinitely many blocks have ⌊n/D⌋ odd, contradicting eventual equality modulo 2D. The same constant-displacement extension works for a finite prefix of any admissible sequence. These arguments determine the supremum and its exclusion. Whether the attainable values fill an interval beginning at S remains open here. [Endpoint and extension proofs](SectionDisplacementTargets.lean)

## Which count controls the section error?

For a replacement x subject to the same bounds pₙ ≤ xₙ ≤ pₙ+n, let m(t) count its terms below t and let π(t) count primes strictly below t. A quantitative prime number theorem gives a sharper conclusion on paper. If (xₙ−pₙ)/n tends to c, then

$$
  \frac{(\pi(t)-m(t))\log^2 t}{t}\longrightarrow c .
$$

In particular this holds at t = 2ᵏ. The input is the unconditional bound on |π(t)−li(t)| in Trudgian’s Theorem 2 for t ≥ 229. It implies an error o(t/log²t). Changing the convention at an integer prime costs at most one. For each fixed a ≥ 0, integration over [t−at/log t,t] gives π(t)−π(t−at/log t) = (a+o(1))t/log²t. Both counts are asymptotic to t/log t. Fix ε > 0. At the last prime index before t−(c+ε)t/log t, the displacement is (c+o(1))t/log t, so that term of x is below t. At the first prime index at or above t−(c−ε)t/log t it is at least t if c > ε. The upper bound m(t) ≤ π(t) suffices when c ≤ ε. Squeeze and let ε decrease to zero. [Trudgian, Theorem 2](https://arxiv.org/pdf/1401.2689)

For every c in [0,1], Lean 4.36 constructs a strictly increasing replacement with rational full sum, any prescribed prime prefix, every prime residue modulo M at its own position, eventual agreement modulo each positive modulus, and (xₙ−pₙ)/n → c. Start with the translated-interval theorem using allowance ⌊√n⌋. Above the prescribed prefix set tₙ = ⌊c(n−⌊√n⌋)⌋. Round this down to the greatest v ≤ tₙ divisible by M and by every M(j+1)! ≤ √v. Maximizing a fixed predicate gives a nondecreasing offset. Once tₙ ≥ M², the rounding loss is at most √tₙ. Adding this common offset leaves room for the interval construction inside pₙ ≤ xₙ ≤ pₙ+n and gives a rational translated sum. [Rounding](DisplacementRounding.lean) · [Rational witness](ProportionalDisplacement.lean)

At c=1/2 a hand check for the threshold formula uses xₙ=pₙ+⌊n/2⌋. At 2⁸=256, x₄₉=229+24=253 and x₅₀=233+25=258. Thus m₈=50 while π₍<₎(256)=54. This example checks indexing and cutoff conventions. The rational witness is supplied by the interval construction.


### Reproduce the section and endpoint checks

For the unconditional section-independence result run `bash research/external/check-shiu.sh` in the prepared 4.33 environment. From the root of this checkout, the following commands reproduce the project-toolchain results, including the sharp displacement endpoint.

```sh
lake build
out="$PWD/.lake/scratch/section-check"
mkdir -p "$out/research"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for m in ErdosResidueTargets ReplacementSectionFamily ReplacementSectionThresholds PrescribedSections SectionDisplacementTargets DisplacementRounding ProportionalDisplacement ThresholdWindowTargets ThresholdDisplacement ThresholdPrimeWindow; do
  lean -o "$out/research/$m.olean" "research/$m.lean" || exit 1
  "$(lean --print-prefix)/bin/leanchecker" -v "research.$m" || exit 1
done
```


### Dyadic threshold verification

For a strictly increasing replacement satisfying $p_n≤x_n≤p_n+n$ and $(x_n-p_n)/n→c$, put $m_k=#\{n:x_n<2^k\}$. Then $(π_{<}(2^k)-m_k)(k\log 2)^2/2^k→c$. On Lean 4.36 the proof uses the prime-window estimate at each fixed positive window parameter. The prepared 4.33 adapter derives that estimate from its strong Chebyshev theorem. The reduction and closed adapter passed independent stock kernel replay. [Reduction](ThresholdDisplacement.lean) · [Window estimate](ThresholdPrimeWindow.lean) · [Closed adapter](external/ThresholdDisplacement.lean)

At $T=32$ and $a=3/11$, the window begins at $32-\lfloor (3/11)·11\rfloor=29$. The strict counts below 32 and below 29 are 11 and 9. Their difference counts 29 and 31.

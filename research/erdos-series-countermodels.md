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

In particular one can choose a rational value, a quadratic irrational or a transcendental value, with the same allowed displacement and congruence requirements. The eventual-agreement cutoff may depend on m. Consequently the prefix counts for any fixed residue word differ by a bounded amount. Its limiting frequency, when it exists, and the property of occurring infinitely often agree for both sequences. Exact agreement at every position for every modulus would determine each term uniquely. Taking h(n) ≤ √n and tending to infinity also preserves the prime number theorem's leading scale. For any originally given diverging allowance one may first replace it by its minimum with ⌊√n⌋.

**Packing the residue classes.** Choose increasing moduli Mₖ = M·k! for k ≥ 1. For each k choose a multiple Qₖ of Mₖ with 2Mₖ φ(Qₖ) ≤ Qₖ and Qₖ ≥ Qₖ₋₁. Such multiples exist since the product of (1−1/p) over primes tends to zero. For an elementary justification, the reciprocal product over primes up to t expands as a sum containing every term 1/j for 1 ≤ j ≤ t. The harmonic sums diverge. Taking a common multiple with Mₖ can only decrease the totient ratio, and multiplying by further powers of an existing prime increases the period without increasing the ratio.

Choose increasing stage boundaries Aₖ in prime-value space. Begin after the preserved prefix. Require Aₖ > Qₖ, require 2Qₖ ≤ h(n) whenever pₙ ≥ Aₖ, and make Aₖ a multiple of both Qₖ₋₁ and Qₖ whenever there is a preceding stage. These are only lower bounds and divisibility requirements, so the boundaries can be chosen successively. Each stage [Aₖ,Aₖ₊₁) splits into complete blocks [a,a+Qₖ). Primes in the block are all coprime to Qₖ, so there are at most φ(Qₖ) of them.

Number the primes within a block from j = 0. For a prime pₙ in position j, allow either of the following values, chosen independently at each position:

    Lₙ = a + Qₖ + 2Mₖj + (pₙ mod Mₖ),      or      Lₙ + Mₖ.

Both lie in [a+Qₖ,a+2Qₖ), retain the residue of pₙ modulo Mₖ, and exceed pₙ by at most 2Qₖ. The two places for a prime lie strictly below both places for the next prime. Successive blocks remain ordered even at a stage change because the next block length is at least the previous one. Before A₁ take the primes themselves. This proves the displacement, initial segment, strict increase and all the stated congruences. The lower choices Lₙ are at most 3pₙ since Aₖ > Qₖ, so their weighted sum converges.

**Filling an interval.** Starting at the first modified index, the optional additions to the series have weights uₙ = Mₖ/2ⁿ⁺¹. Their sum is positive and finite. Since the Mₖ are nondecreasing, the sum of all weights after n is at least uₙ. Consequently their subset sums fill the whole interval from zero to their sum. Indeed, with residual target y in [0, uₙ + tail], skip uₙ if y ≤ tail and take uₙ otherwise. In either case the remaining target belongs to [0, tail]. Those tails tend to zero, which proves exact representation. Adding the convergent series of lower choices gives the claimed interval. This proof is on paper. The complete statement is `intervalWithAllResidues`.

**Why the size allowance matters.** If instead 0 ≤ xₙ−pₙ ≤ C for one fixed integer C and xₙ ≡ pₙ eventually modulo every fixed integer, choose modulus C+1. Eventually the only available displacement is zero. The two series then differ by a dyadic rational from finitely many initial terms. Lean checks the eventual-equality statement as `boundedRigidity_proof`. The distinction is between a constant allowance and an arbitrarily slowly diverging one. [Lean statement and rigidity proof](ErdosResidueTargets.lean)

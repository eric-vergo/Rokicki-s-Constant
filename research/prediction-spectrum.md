# All limiting errors of congruence predictions

Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex.

For each odd prime P for which 2 is a square, let Y(P) mean that its least quadratic nonresidue is 3 modulo 4. A rule reads only P modulo a fixed positive integer m and answers yes or no. Its error is the limiting fraction of these eligible primes on which its answer is wrong. Every such limit exists, and Lean verifies the minimum at each m. [Arbitrary-modulus theorem](../RokickiConstantPNT/ArbitraryModulusPrediction.lean)

## Range across all moduli

Lean proves that the set of all limiting errors on the eligible primes is

$$
  \{a+b\rho : a,b\in\mathbb Q,\quad |b|\le 1,\quad 0<a+b\rho<1\}.
$$

Irrationality of ρ makes the rational coefficients unique. Every rational strictly between zero and one occurs. Half of ρ occurs too. The number 2ρ−1 is in (0,1), as its first binary digits show, and its slope of two excludes it. The proof constructs a deterministic rule for every value in the displayed set. [Prime-count theorem](SpectrumTransfer.lean) · [Construction](SpectrumTransferSufficiency.lean)

**Necessity.** Let the first N odd primes include all odd prime factors of m, set Q = 8∏ᵢ₌₁ᴺrᵢ and L = lcm(m,Q). Partition the eligible primes into reduced classes modulo L. Finitely many prime divisors of L have no effect on a limit. The classes have equal mass by the prime number theorem in progressions. Eligibility and the signs of the first N odd primes are constant within each such class by reciprocity. If any of these primes is a nonsquare, the least one fixes Y. Let α be the total mass of the resolved classes predicted incorrectly, relative to all eligible primes. It is rational.

The unresolved classes have total mass w = 2⁻ᴺ by the finite sign law. Each later odd prime is coprime to L, so the probability of Y in **each** unresolved class is the same binary tail E = 2ᴺρ−A, where A = ⌊2ᴺρ⌋. Let u be the total mass of unresolved classes predicted yes. The error is α + u + (w−2u)E. Its slope is 1−2u/w and belongs to [−1,1]. As 0 < E < 1 and w > 0, both correct and incorrect predictions have positive mass. [Conditional law for a general modulus](../RokickiConstantPNT/LeastNonresiduePrediction.lean)

**Sufficiency.** Fix an admissible value v = a+bρ and choose N such that w < min(v,1−v). On unresolved classes, prescribe a fraction t = (1−b)/2 of yes predictions. Their contribution h = w((1−t)E+t(1−E)) has slope b and satisfies 0 < h < w. Deliberately reverse the correct outcome on a fraction s = (v−h)/(1−w) of resolved cases. The coefficient of ρ cancels in v−h, so s is rational, and the bounds on w give 0 < s < 1. These choices give total error v.

The Lean construction takes a common denominator d of s and t, then K = N+d, Q = Q_K and modulus dQ. Every prime factor of d already divides Q. Each eligible residue γ modulo Q therefore has exactly d eligible lifts γ+jQ, 0 ≤ j < d, with equal mass. These lifts give the same square tests through level K. On classes unresolved through level K, the conditional law of the later first nonsquare also agrees across all lifts. On a class resolved by the first N signs, flip its correct answer when j < ds. On a class unresolved at N, answer yes when j < dt. The resulting fixed rule realizes the two prescribed fractions even when the outcome is determined by a later prime. [Lift rule and its limiting error](SpectrumTransferSufficiency.lean)

## Counts for the canonical moduli

At Q = Q_N there are H = φ(Q)/2 eligible reduced classes. Exactly U = H/2ᴺ are unresolved, leaving R = H−U resolved. If j resolved guesses are wrong and k unresolved guesses are yes, the error equals

$$
       \frac{j+k+(U-2k)E}{H}.
$$

Here 0 ≤ j ≤ R and 0 ≤ k ≤ U. The tail E is irrational. Equality of two such errors therefore forces first k and then j to agree. The multiplicity of the rate among rules restricted to eligible classes is binom(R,j) binom(U,k), because the two sets of choices can be made independently. Lean verifies both the limiting error on actual prime inputs and the number of eligible-class rules that attain it. [Canonical rate and multiplicity theorems](SpectrumTransferMultiplicity.lean)

| Modulus Q | Eligible classes | Unresolved | Rules | Distinct limiting errors |
|---:|---:|---:|---:|---:|
| 8 | 2 | 2 | 4 | 3 |
| 24 | 4 | 2 | 16 | 9 |
| 120 | 16 | 4 | 65,536 | 65 |

For a hand check modulo 24, the eligible classes are 1, 7, 17 and 23. On 7 and 17 the least nonsquare is 3. On 1 and 23, Y has the same conditional probability E₁. Guess yes on 1, 7 and 17. The last two resolved guesses are correct. The unresolved classes 1 and 23 contribute (1−E₁)/4 and E₁/4 in that order, for a total error of exactly one quarter.

Run the symbolic enumeration and the prime census locally with `python3 -I -B research/check-prediction-spectrum.py --limit 1000000`. Below the strict cutoff there are 39,221 eligible primes. The example rules modulo 8, 24, 144 and 480 give 19,613, 9,789, 13,113 and 13,755 errors. Their respective limiting rates computed from the class formula are 1/2, 1/4, 1/3 and ρ/2. The CLI also checks the multiplicity of every rate in the table and certifies the dyadic rounding in the modulus-budget table. A separate CLI test enumerates squares directly for primes below 1,000. [Census](check-prediction-spectrum.py) · [Test](../tests/test_prediction_spectrum.py)

## Can the canonical moduli alone realize every rate?

**Every admissible rate occurs at every sufficiently large canonical modulus** Q_N. This is stronger than realization at some freely chosen modulus. Write the rate v = a+bρ in its unique rational representation and put A_N = ⌊2ᴺρ⌋. There are H = 2ᴺU eligible classes and U = 2∏ᵢ₌₁ᴺ((rᵢ−1)/2) unresolved classes. Choose

$$
 k=(1-b)U/2,\qquad j=Ha-k+bUA_N .
$$

For a common positive denominator d of a and b, choose an odd prime r ≡ 1 modulo 4d by Dirichlet's theorem. Once r appears in the product, 2d divides U at every subsequent level. Thus k and j are integers and 0 ≤ k ≤ U. Substituting E = 2ᴺρ−A_N in the class formula gives exactly v. Its unresolved contribution lies between zero and U/H = 2⁻ᴺ. Once this is smaller than both v and 1−v, the required resolved contribution j/H lies in [0,1−U/H], so 0 ≤ j ≤ H−U. The independent choices of the two sets of classes realize the rate.

For example, at any fixed level the rational rates alone are precisely (j+U/2)/H for integers 0 ≤ j ≤ H−U. Indeed irrationality forces k = U/2. At modulus 24 this gives 1/4, 1/2 and 3/4. For a reduced rational x = f/g strictly between zero and one, the first level is the smallest N satisfying **both** g dividing H and 2ᴺ⁺¹ min(f,g−f) ≥ g. Indeed j = Hx−U/2 must be an integer between zero and H−U, and U is even. For 1/3 the first level is N = 3, modulus 840, with H = 96, U = 12 and j = 26. For ρ/2 the first level is N = 2, modulus 120. The required counts are j = 3, k = 1. Answering yes on the six residues 1, 41, 79, 89, 103 and 113 works. Among the eligible residues it gives three wrong resolved answers and one unresolved yes, so its error is (4+2E₂)/16 = ρ/2. Exactly binom(12,3) binom(4,1) = 880 rules attain this rate, also checked by enumerating all 65,536 rules with representatives classified by explicit squares.

The first canonical modulus can exceed the smallest unrestricted modulus. For example, on eligible primes the rule answering yes on 1, 5, 7 modulo 12 agrees with the quarter-error rule modulo 24. Every positive m < 12 misses the first required sign in the sharp minimum-error theorem, so its minimum is min(ρ,1−ρ) > 1/4, as follows from the prefix 1011 and the strict binary tail bound. Hence 12 is the least positive modulus for error 1/4. This minimality argument is on paper. [Sharp minimum for arbitrary moduli](PredictionModulusTargets.lean)

Lean proves eventual realization and characterizes the *first* canonical modulus attaining a specified a+bρ by a finite search over count pairs at and below that level. [Eventual and first-level theorems](CanonicalEventual.lean) The integrality of the displayed k,j together with the two count bounds gives an exact test for each N.

## How closely can a fixed modulus approximate an arbitrary target rate?

For the canonical modulus of level N, let δ = min(E_N,1−E_N) and θ = 1−2δ. With H eligible classes, U unresolved and R = H−U, the set of rates, multiplied by H, is precisely

$$
 Uδ+\{j+kθ: 0≤j≤R,\ 0≤k≤U,\ j,k\in\mathbb Z\}.
$$

Indeed one can start with the best prediction on each class, then reverse any j resolved and k unresolved predictions. The largest distance from a point in [0,1] to the nearest attainable rate is therefore

$$
 \frac{1}{H}\max\bigl(Uδ,\tfrac12-δ\bigr).
$$

The two endpoints have distance Uδ/H. For R > 0 each row in the displayed sum has spacing θ. If Uθ < 1 the gaps between successive rows have length 1−Uθ. If Uθ ≥ 1 the row intervals overlap and all gaps have length at most θ. The first positive step is θ, so the largest internal gap is max(θ,1−Uθ) before division by H. Its half contributes to the covering distance. The term (1−Uθ)/2 never exceeds Uδ since U ≥ 1. At level zero R = 0, and its single row gives the same formula.

For all sufficiently large N the endpoints are farthest and the distance is the optimal prediction error 2⁻ᴺδ. The checked two-sided dyadic approximation bound with ε = 1 gives δ > 2⁻ᴺ eventually, and U = 2∏ᵢ₌₁ᴺ((rᵢ−1)/2) ≥ 2ᴺ for N ≥ 1. Every target between the optimal rate and its complement is within 1/(2H) of some attainable rate. In particular this holds on every fixed closed interval inside (0,1) for large N. These geometric consequences of the checked multiplicity formula are on paper. [Two-sided dyadic theorem](../RokickiConstantPNT/Errors.lean) · [Finite-class theorem](SpectrumTransferMultiplicity.lean)

## Reproducing the Lean checks

From the project root, use the pinned toolchain and compile the research modules in dependency order.

```sh
lake build
lake env leanchecker -v RokickiConstantPNT.ArbitraryModulusPrediction
lake env lean research/AuditExtensions.lean
out="$PWD/.lake/scratch/prediction-spectrum/check"
mkdir -p "$out/research"
lake env lean -o "$out/research/PredictionModulusTargets.olean" research/PredictionModulusTargets.lean
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for m in PredictionSpectrumTargets SpectrumTransferTargets SpectrumTransferQuarter SpectrumTransferNecessity SpectrumTransferSufficiency SpectrumTransfer SpectrumTransferMultiplicity; do
  lean -o "$out/research/$m.olean" "research/$m.lean" || exit 1
  "$(lean --print-prefix)/bin/leanchecker" -v "research.$m" || exit 1
done
python3 -I -B -m unittest discover -s tests -p test_prediction_spectrum.py
```

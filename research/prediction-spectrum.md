# All limiting errors of congruence predictions

Authors: Eric Vergo, OpenAI Codex.

For each odd prime P for which 2 is a square, let Y(P) mean that its least quadratic nonresidue is 3 modulo 4. A rule reads only P modulo a fixed positive integer m and answers yes or no. Its error is the limiting fraction of these eligible primes on which its answer is wrong. Every such limit exists, and Lean verifies the minimum at each m. [Arbitrary-modulus theorem](../RokickiConstantPNT/ArbitraryModulusPrediction.lean)

## Range across all moduli

The set of errors has the following description on paper:

$$
  \{a+b\rho : a,b\in\mathbb Q,\quad |b|\le 1,\quad 0<a+b\rho<1\}.
$$

Irrationality of ρ makes the rational coefficients unique. Every rational strictly between zero and one occurs. Half of ρ occurs too. The number 2ρ−1 is in (0,1), as its first binary digits show, and its slope of two excludes it. The Lean file proves the range for the two rational fractions used in the construction below. Transferring the range in both directions to the actual prime counts remains a formalization target. [Lean statements and mixture theorem](PredictionSpectrumTargets.lean)

**Necessity.** Let the first N odd primes include all odd prime factors of m, set Q = 8∏ᵢ₌₁ᴺrᵢ and L = lcm(m,Q). Partition the eligible primes into reduced classes modulo L. Finitely many prime divisors of L have no effect on a limit. The classes have equal mass by the prime number theorem in progressions. Eligibility and the signs of the first N odd primes are constant within each such class by reciprocity. If any of these primes is a nonsquare, the least one fixes Y. Let α be the total mass of the resolved classes predicted incorrectly, relative to all eligible primes. It is rational.

The unresolved classes have total mass w = 2⁻ᴺ by the finite sign law. Each later odd prime is coprime to L, so the probability of Y in **each** unresolved class is the same binary tail E = 2ᴺρ−A, where A = ⌊2ᴺρ⌋. Let u be the total mass of unresolved classes predicted yes. The error is α + u + (w−2u)E. Its slope is 1−2u/w and belongs to [−1,1]. As 0 < E < 1 and w > 0, both correct and incorrect predictions have positive mass. [Conditional law for a general modulus](../RokickiConstantPNT/LeastNonresiduePrediction.lean)

**Sufficiency.** Fix an admissible value v = a+bρ and choose N such that w < min(v,1−v). On unresolved classes, prescribe a fraction t = (1−b)/2 of yes predictions. Their contribution h = w((1−t)E+t(1−E)) has slope b and satisfies 0 < h < w. Deliberately reverse the correct outcome on a fraction s = (v−h)/(1−w) of resolved cases. The coefficient of ρ cancels in v−h, so s is rational, and the bounds on w give 0 < s < 1. These choices give total error v.

Both fractions can be realized by a deterministic rule. Take a common denominator d of s and t. Set M = Qd and observe P modulo dM. Over each reduced class c modulo M, use the lift index j in c+jM, where 0 ≤ c < M and 0 ≤ j < d. On resolved classes flip when j < ds. On unresolved classes predict yes when j < dt. To justify using these fractions even for outcomes decided by later primes, fix K ≥ N and put C = lcm(M,Q_K). Every prime dividing d already divides M, and extending Q to Q_K adds odd primes only to the first power. Therefore C/M is coprime to d. The d lifts of a single reduced class modulo C to modulus dC are all reduced and equiprobable. Their indices modulo dM visit every j exactly once since their successive indices differ by C/M modulo d. Thus the prescribed fractions apply even after fixing the first K signs. The remaining unresolved mass is 2⁻ᴷ and tends to zero. This proves the claimed error for one fixed rule and modulus for each v.

## Counts for the canonical moduli

At Q = Q_N there are H = φ(Q)/2 eligible reduced classes. Exactly U = H/2ᴺ are unresolved, leaving R = H−U resolved. If j resolved guesses are wrong and k unresolved guesses are yes, the error equals

$$
       \frac{j+k+(U-2k)E}{H}.
$$

Here 0 ≤ j ≤ R and 0 ≤ k ≤ U. The tail E is irrational. Equality of two such errors therefore forces first k and then j to agree. The multiplicity of the rate among rules restricted to eligible classes is binom(R,j) binom(U,k), because the two sets of choices can be made independently.

| Modulus Q | Eligible classes | Unresolved | Rules | Distinct limiting errors |
|---:|---:|---:|---:|---:|
| 8 | 2 | 2 | 4 | 3 |
| 24 | 4 | 2 | 16 | 9 |
| 120 | 16 | 4 | 65,536 | 65 |

For a hand check modulo 24, the eligible classes are 1, 7, 17 and 23. On 7 and 17 the least nonsquare is 3. On 1 and 23, Y has the same conditional probability E₁. Guess yes on 1, 7 and 17. The last two resolved guesses are correct. The unresolved classes 1 and 23 contribute (1−E₁)/4 and E₁/4 in that order, for a total error of exactly one quarter.

Run the symbolic enumeration and the prime census locally with `python3 -I -B research/check-prediction-spectrum.py --limit 1000000`. Below the strict cutoff there are 39,221 eligible primes. The example rules modulo 8, 24, 144 and 480 give 19,613, 9,789, 13,113 and 13,755 errors. Their respective limiting rates computed from the class formula are 1/2, 1/4, 1/3 and ρ/2. The CLI also checks the multiplicity of every rate in the table and certifies the dyadic rounding in the modulus-budget table. A separate CLI test enumerates squares directly for primes below 1,000. [Census](check-prediction-spectrum.py) · [Test](../tests/test_prediction_spectrum.py)

## Reproducing the Lean checks

From the project root, use the pinned toolchain and place the two research modules under the same temporary search root.

```sh
lake build
lake env leanchecker -v RokickiConstantPNT.ArbitraryModulusPrediction
lake env lean research/AuditExtensions.lean
out="$PWD/.lake/scratch/prediction-spectrum/check"
mkdir -p "$out/research"
lake env lean -o "$out/research/PredictionModulusTargets.olean" research/PredictionModulusTargets.lean
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean -o "$out/research/PredictionSpectrumTargets.olean" research/PredictionSpectrumTargets.lean
"$(lean --print-prefix)/bin/leanchecker" -v research.PredictionSpectrumTargets
python3 -I -B -m unittest discover -s tests -p test_prediction_spectrum.py
```

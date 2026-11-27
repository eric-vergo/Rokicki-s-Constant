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
python3 -I -B research/check-gap-tails.py --full
```
